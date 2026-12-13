"""Audit the positive NAE wire compiler and counted suffixes."""

from collections import Counter
from dataclasses import replace
import json
from pathlib import Path
import unittest

from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import decode_with_tag, encode_with_tag
from np.registry import registry
from np.research.nae_reverse.aliases import routes
from np.research.lean_checked_replay import checked_build
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from np.tests.test_nae_aliases import NaeAliasTests, census, inventory, profiles, sources

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODULE = 'AuditedNaeAliases'
RECEIPT = 'results/nae-aliases-lean.json'
INPUTS = (
    'research/nae_reverse/aliases/routes.py', 'research/nae_reverse/aliases/verify.py',
    'research/nae_reverse/fibers/routes.py', 'research/nae_reverse/phase_pairs.py', 'tests/test_nae_fibers.py',
    'research/nae_reverse/compact.py', 'research/bijective_context.py', 'tests/test_nae_aliases.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py', 'optimality/memory.py', 'reductions.py', 'routing.py',
    'registry.py', 'model.py', 'graphs.py', 'classic.py', 'classic_sizes.py', 'formulas.py',
    'testing/fixtures.py', 'lab.py', 'routes.json', 'reductions.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('NPFormal.NaeAliases.' + name for name in """
pivotal bank_minimum one_minimum binary_minimum rotate_twice oriented_accepts orientation
wire_eval wire_ne body_valid tape_positive aliases body_eval semantics compiled_equiv aliasReduction
reduction body_size compiled_size dimensions reduction_size tests_lower capacity strict_capacity frame_optimal copy_optimal
positive_pad padded_accepts tag divided tag_size decision exact_count divided_count transport
decideThrough pinnedCount rawCount
""".split()) + tuple('NPFormal.' + name for name in """
PositiveNaeAnchor.phase_minimum PositiveNaeAnchor.phase_semantics PositiveNaeUnique.flipped_mono
PositiveNaeWitnesses.exact PositiveNaeWitnesses.tape_semantics PositiveNaeWitnesses.target_size
NaeWitnesses.normalized NaeWitnesses.counted
""".split())


def call(p):
    def row(c):
        return '⟨' + ','.join(f'⟨{abs(a)-1},{str(a > 0).lower()}⟩' for a in c) + '⟩'
    return f'  NaeAliasesProbe.probe ⟨{p.nvars},[{",".join(map(row, p.clauses))}]⟩'


def compare(replay):
    inputs = list(profiles())
    stats = Counter()
    samples = replay(f'import {MODULE}', [call(p) for p in inputs], 24)
    for p, ((ordinary, tagged, xs), (pinned, ys)) in zip(inputs, samples, strict=True):
        a = routes.build(p)
        b = routes.build(p, contract='strict_division')
        c = routes.build(replace(p, kind=routes.signed.PINNED))
        stats['profiles'] += 1
        for r, layout in ((a, ordinary), (b, tagged), (c, pinned)):
            q = r.target
            assert layout == [q.nvars, [[[x, True] for x in row] for row in q.clauses]], (p, layout)
            stats['layouts'] += 1
        for r, words in ((a, xs), (c, ys)):
            sources_seen = sources(r.source)
            assert len(words) == len(sources_seen) and {tuple(t[0]) for t in words} == sources_seen
            for x, y, back, *rest in words:
                assert r.encode(tuple(x)) == tuple(y) and r.decode(tuple(y)) == tuple(back) == tuple(x)
                stats['round_trips'] += 1
                if r is a:
                    pairs, = rest
                    assert len(pairs) == 2
                    for i, (z, w, tag) in enumerate(pairs):
                        assert i == tag and encode_with_tag(b, tuple(x), i) == tuple(z)
                        assert decode_with_tag(b, tuple(z)) == (tuple(w), tag) == (tuple(x), i)
                        stats['round_trips'] += 1
    return dict(stats)


def check_prefixes(roster, direct):
    stats = Counter()
    for ok in (False, True):
        inputs = boundary_examples(ok)
        for row in roster:
            src = inputs[row['source']]
            original = set(oracle_models(src))
            assert len(original) == int(ok)
            if not direct:
                prefix = build_path(row['source'], row['prefix'][:-1], src)
            for mode in routes.CONTRACTS:
                r = routes.build(src, contract=mode) if direct else routes.through_prefix(prefix, contract=mode)
                target = routes.PINNED if mode == 'exact' and not direct else routes.RAW
                assert (r.source_id, r.target_id) == (row['source'], target)
                if not direct:
                    stats['normalized_inventories'] += mode == 'exact'
                actual = inventory(r, original, mode)
                stats['complete_inventories'] += 1
                stats[mode+'_'+('positive' if ok else 'negative')] += 1
                stats[mode+'_words'] += len(actual)
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete NAE checks')
    memory = limit_memory(1650)
    roster = list(routes.raw_consumers(registry(), route_registry()))
    direct = list(routes.consumers(registry(), route_registry()))
    assert len(direct) == 1 and len(roster) == len({row['source'] for row in roster}) == 48
    with checked_build(ROOT, modules=('AliasProbe', 'AliasPaths'), inputs=INPUTS, receipts=(),
                       local_roots=(HERE, HERE.parent, HERE.parent/'fibers', ROOT/'research/triples',
                                    ROOT/'research/positive_bank', ROOT/'research/exact_one_reverse'),
                       namespace=MODULE, generated='import AliasProbe\nimport AliasPaths\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        comparison = compare(replay)
        print(comparison, flush=True)
        checks = check_prefixes(roster, False)
        single = check_prefixes(direct, True)
        print(checks, single, census(), flush=True)
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(NaeAliasTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 6:
            raise RuntimeError('incomplete positive NAE checks')
    report = dict(successful=True, scope='Retain oriented labels, five phase vertices and indexed tests. '
                  'Allow arbitrary simple triples in the complement bank. Fix the incoming signed stage. '
                  'Direct exact uses raw positive NAE. Composed exact pins the first label. Python replay finite.',
                  census=census(), raw_consumers=roster, registered_consumers=direct,
                  labelled=checks, prefixes=single, replay=comparison,
                  tests_run=result.testsRun, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
