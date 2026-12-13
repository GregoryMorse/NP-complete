"""Check the bank theorem, polarity compiler and strict tag against Python."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
import unittest

from np.families.boolean import triple_count, triple_models
from np.lab import oracle_models
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import registry
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from np.transforms.boolean import exact_one_positive
from np.research.lean_checked_replay import checked_build
from np.research.positive_bank import routes
from np.tests.test_positive_bank import PositiveBankTests, examples, census

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = 'AuditedPositiveBank'
RECEIPT = 'results/positive-bank-lean.json'
INPUTS = (
    'research/positive_bank/routes.py', 'research/positive_bank/verify.py',
    'tests/test_positive_bank.py', 'research/bijective_context.py',
    'research/lean_route_build.py', 'research/graph_deletion/lean_replay.py',
    'research/graph_deletion/verify_fan.py', 'research/exact_one_reverse/verify_positive_index.py',
    'optimality/memory.py', 'reductions.py', 'routing.py', 'registry.py', 'model.py', 'graphs.py',
    'classic.py', 'classic_sizes.py', 'formulas.py', 'testing/fixtures.py', 'lab.py',
    'routes.json', 'reductions.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('PositiveBank.' + name for name in (
    'obstruction capacity row_bound local_bound read observe trap_eq refs strict_refs free_ref '
    'involution literal_eval semantics labels mixed_labels least_labels unique_owners reverse_semantics '
    'phase compact size positive_pad split_word join_word padded_accepts tag divided tagged_size '
    'route taggedRoute decision exact_count divided_count extend attained lower optimal'
).split()) + tuple('NPFormal.ExactOnePositiveIndex.' + name for name in (
    'covered', 'populated_witness', 'exact', 'target_size'
))


def call(p):
    rows = ['⟨' + ','.join(f'⟨{abs(x)-1},{str(x>0).lower()}⟩' for x in row) + '⟩' for row in p.clauses]
    return f'  PositiveBank.probe ⟨{p.nvars},[{",".join(rows)}]⟩'


def replay_inputs(replay, inputs):
    """Match the signed alphabet and the ordered pairs in small_sources()."""
    calls = []
    for n in range(4):
        calls.append(f'  PositiveBank.probe ⟨{n},[]⟩')
        k = (2*n)**3
        if k:
            calls.append(f'  PositiveBank.casesFor {n} false 0 {k}')
        if n in (1, 2):
            for i in range(0, k, 16):
                calls.append(f'  PositiveBank.casesFor {n} true {i} {min(i+16,k)}')
    calls.extend(call(p) for p in inputs[-3:])
    return replay(f'import {MODULE}', calls, 2)


def view(p):
    return [p.nvars, [[(abs(x), x > 0) for x in row] for row in p.clauses]]


def compare(replay):
    inputs = list(examples())
    stats = Counter()
    for p, sample in zip(inputs, replay_inputs(replay, inputs), strict=True):
        r = routes.build(p)
        tagged = routes.build(p, contract='strict_division')
        old = exact_one_positive(p).target
        words = []
        for i in range(1 << p.nvars):
            w = tuple(bool(i >> j & 1) for j in range(p.nvars))
            if not p.accepts(w):
                continue
            y = r.encode(w)
            pairs = []
            for digit in (0, 1):
                z = encode_with_tag(tagged, w, digit)
                pairs.append([z, *decode_with_tag(tagged, z)])
            words.append([w, y, r.decode(y), pairs])
        assert json.dumps([view(r.target), view(tagged.target), words]) == json.dumps(sample), p
        stats['profiles'] += 1
        stats['layouts'] += 2
        stats['strictly_smaller'] += old.nvars > r.target.nvars
        stats['words'] += len(words)
        stats['negative'] += not words
        stats['variables_saved'] += old.nvars-r.target.nvars
        stats['rows_saved'] += len(old.clauses)-len(r.target.clauses)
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
            old = exact_one_positive(prefix.target).target
            for mode in routes.CONTRACTS:
                r = routes.through_prefix(prefix, contract=mode)
                assert (r.source_id, r.target_id) == (row['source'], row['target'])
                assert r.predicted_size == r.target.size
                actual = set(triple_models(r.target))
                assert triple_count(r.target) == len(actual)
                d = count_factor(r)
                assert d == 1+int(mode == 'strict_division')
                assert recover_count(r, len(actual)) == len(original)
                pairs = set(product(original, range(d)))
                assert {encode_with_tag(r, w, tag) for w, tag in pairs} == actual
                assert {decode_with_tag(r, y) for y in actual} == pairs
                assert bool(actual) == ok
                stats['complete_inventories'] += 1
                stats[mode+'_'+('positive' if ok else 'negative')] += 1
                stats['target_words'] += len(actual)
                if mode == 'exact':
                    assert r.target.nvars <= old.nvars and len(r.target.clauses) <= len(old.clauses)
                    stats['variables_saved'] += old.nvars-r.target.nvars
                    stats['rows_saved'] += len(old.clauses)-len(r.target.clauses)
                    stats['smaller_prefix_images'] += r.target.nvars < old.nvars
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete bank checks')
    memory = limit_memory(1450)
    roster = list(routes.consumers(registry(), route_registry()))
    assert roster and len(roster) == len({row['id'] for row in roster})
    with checked_build(ROOT, modules=('BankProbes',), inputs=INPUTS,
                       receipts=('results/exact-one-positive-index-lean.json',),
                       local_roots=(HERE, ROOT/'research/exact_one_reverse', ROOT/'research/nae_reverse',
                                    ROOT/'research/triples'),
                       namespace=MODULE, generated='import BankProbes\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        comparison = compare(replay)
        print(comparison, flush=True)
        profiles = check_prefixes(roster)
        print(profiles, flush=True)
        tables = census()
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(PositiveBankTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != 4:
            raise RuntimeError('incomplete bank checks')
    report = dict(successful=True, scope='Retain each input with a choice of polarity. Keep the source '
                  'triples after literal substitution. The complement guard must work independently '
                  'on all input assignments, with multiple extensions on each input for strict division. '
                  'Any bijective prefix is fixed. Python correspondence is finite.',
                  registered_consumers=roster, prefixes=profiles, replay=comparison,
                  census=tables, tests_run=result.testsRun, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
