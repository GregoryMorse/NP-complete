"""Audit the compact matching compiler and count its ordinary target masks."""

import json
from pathlib import Path
import unittest

from collections import Counter
from itertools import product
from np.families.set_matching import count, models
from np.lab import oracle_models
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import registry
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from np.research.matching_choices import routes
from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.tests.test_matching_choices import MatchingChoices, fixtures

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = 'AuditedMatchingChoices'
RECEIPT = 'results/matching-choices-lean.json'
INPUTS = (
    'research/matching_choices/routes.py', 'research/matching_choices/verify.py',
    'tests/test_matching_choices.py', 'research/lean_route_build.py', 'research/bijective_context.py',
    'research/graph_deletion/lean_replay.py', 'research/graph_deletion/verify_fan.py',
    'model.py', 'graphs.py', 'classic_sizes.py', 'formulas.py',
    'classic.py', 'lab.py', 'testing/fixtures.py', 'reductions.py', 'optimality/memory.py',
    'routing.py', 'registry.py', 'reductions.json', 'routes.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('MatchingChoices.' + name for name in (
    'single positive minimum diff distance two_ports strict_minimum complete achieved '
    'cells_spec picks_mem core_mem free_mem disjoint_rows unique number_inj number_onto triple_inj '
    'tape_length dimensions row_mem row_locate locate_row present on_row flatten_expand expand_flatten '
    'column_eq valid color_paint free_paint on_private on_y paint_read at_core hits_iff full_three '
    'x_iff z_iff full_id axes introduce eliminate sign_test legal literal_match word_color put coherent get '
    'used unused_bit recover tagged extra_recovery pack decode digit forward reverse decision parsimonious '
    'divided route taggedRoute decisionRoute exact_count divided_count Price.baseline Price.multiple_of_count '
    'Price.strict_table Price.ordinary Price.strict_product Price.branches_minimum Price.optimal Price.x3c'
).split()) + tuple('NPFormal.' + name for name in (
    'MatchingPorts.toX3C MatchingPorts.toThreshold MatchingPorts.threshold_dimensions '
    'MatchingPorts.x3c_dimensions MatchingTransfers.perfectToPacking MatchingTransfers.packing_dimensions '
    'ExactOneMatching.source_semantics MatchingOccurrenceCycle.closed_extract '
    'MatchingBinaryMinimum.binary_port_models MatchingBinaryMinimum.two_matching_lower_bound'
).split())


def call(p):
    rows = ['⟨' + ','.join(f'⟨{abs(x)-1},{str(x>0).lower()}⟩' for x in row) + '⟩' for row in p.clauses]
    return f'  MatchingChoices.probe ⟨{p.nvars},[{",".join(rows)}]⟩'


def replay_inputs(replay, inputs):
    """Match fixtures() order. Generate the large two-clause batches inside Lean."""
    header = f'import {MODULE}'
    start = 5+6**3
    stop = start+4**6+2**6
    yield from replay(header, [call(p) for p in inputs[:start]], 56)
    yield from replay(header, [f'  MatchingChoices.pairs false {i} {i+16}' for i in range(0, 64, 16)], 1)
    yield from replay(header, ['  MatchingChoices.pairs true 0 8'], 1)
    yield from replay(header, [call(p) for p in inputs[stop:]], 8)


def compare(replay):
    inputs = list(fixtures())
    stats = Counter()
    for p, sample in zip(inputs, replay_inputs(replay, inputs), strict=True):
        stats['profiles'] += 1
        for mode, observed in zip(routes.CONTRACTS, sample, strict=True):
            r = routes.build(p, contract=mode)
            q = r.target
            words = []
            for i in range(1 << p.nvars):
                w = tuple(bool(i >> j & 1) for j in range(p.nvars))
                if not p.accepts(w):
                    continue
                if mode == 'strict_division':
                    for digit in (0, 1):
                        y = encode_with_tag(r, w, digit)
                        words.append([y, *decode_with_tag(r, y)])
                else:
                    y = r.encode(w)
                    words.append([y, r.decode(y), 0])
            assert json.dumps([q.part_size, q.triples, words]) == json.dumps(observed), (p, mode)
            stats['layouts'] += 1
            stats['words'] += len(words)
    return dict(stats)


def check_prefixes(roster):
    stats = Counter()
    for ok in (False, True):
        inputs = boundary_examples(ok)
        for row in roster:
            src = inputs[row['source']]
            original = tuple(oracle_models(src))
            assert len(original) == int(ok)
            prefix = build_path(row['source'], row['prefix'], src)
            k = len(prefix.target.clauses)
            stats['largest_clause_count'] = max(stats['largest_clause_count'], k)
            for mode in routes.CONTRACTS:
                r = routes.through_prefix(prefix, row['target'], contract=mode)
                assert (r.source_id, r.target_id) == (row['source'], row['target'])
                assert r.predicted_size == r.target.size
                actual = set(models(r.target))
                assert count(r.target) == len(actual)
                if mode == 'decision':
                    assert {r.encode(w) for w in original} == actual
                    assert all(r.decode(y) in original for y in actual)
                else:
                    d = count_factor(r)
                    assert d == 1+int(mode == 'strict_division')
                    assert recover_count(r, len(actual)) == len(original)
                    pairs = set(product(original, range(d)))
                    assert {encode_with_tag(r, w, tag) for w, tag in pairs} == actual
                    assert {decode_with_tag(r, y) for y in actual} == pairs
                assert bool(actual) == ok
                stats['complete_inventories'] += 1
                stats[mode+'_'+('positive' if ok else 'negative')] += 1
                stats['matchings'] += len(actual)
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete matching checks')
    memory = limit_memory(1450)
    roster = list(routes.consumers(registry(), route_registry()))
    assert roster and len(roster) == len({row['id'] for row in roster})
    with checked_build(ROOT, modules=('CompactProbes',), inputs=INPUTS,
                       receipts=(), local_roots=(HERE, ROOT/'research/set_matching', ROOT/'research/triples'),
                       namespace=MODULE, generated='import CompactProbes\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        comparison = compare(replay)
        print(comparison, flush=True)
        profiles = check_prefixes(roster)
        print(profiles, flush=True)
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(MatchingChoices)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 3:
            raise RuntimeError('incomplete matching checks')
    report = dict(successful=True, scope='Fixed occurrence cycles, three private colors per clause and '
                  'independent two-choice components for retained free bits. Strict comparison tests every '
                  'independent one-true pattern. Prefix and final adapter are fixed bijections. '
                  'Lean checks the numbered compiler and witness maps. Python correspondence is finite.',
                  registered_consumers=roster, prefixes=profiles, replay=comparison,
                  tables=8**6, tests_run=result.testsRun, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
