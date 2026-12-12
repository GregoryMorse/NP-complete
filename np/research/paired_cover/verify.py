"""Lean audit and independent finite counting for paired coverage and domination."""

from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from np.families.domination import dominating_models
from np.formal.check_sat_subset_sum import bits, cases
from np.lab import oracle_models
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import registry
from np.research.lean_checked_replay import checked_build
from np.research.maxsat.clause_frontier import minimal_rows
from np.research.mixed_radix.verify_lean import lean_instance
from np.routing import build_path, route_registry
from np.set_cover import models as set_models
from np.testing.fixtures import boundary_examples
from . import census, local_tables, routes, triangle

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = 'AuditedPairedCover'
RECEIPT = 'results/paired-cover-lean.json'
INPUTS = (
    'research/paired_cover/verify.py', 'research/paired_cover/routes.py',
    'research/paired_cover/triangle.py', 'research/paired_cover/Probes.lean.in',
    'research/paired_cover/census.py', 'research/paired_cover/local_tables.py',
    'research/lean_route_build.py', 'research/mixed_radix/verify_lean.py',
    'research/graph_deletion/lean_replay.py', 'research/graph_deletion/verify_fan.py',
    'research/maxsat/clause_frontier.py', 'formal/check_sat_subset_sum.py',
    'model.py', 'graphs.py', 'set_cover.py', 'set_sizes.py', 'classic_sizes.py', 'formulas.py',
    'classic.py', 'lab.py', 'testing/fixtures.py', 'reductions.py', 'optimality/memory.py',
    'routing.py', 'registry.py', 'reductions.json', 'routes.json', 'reduction_formulas.json',
    *(p.relative_to(ROOT).as_posix() for p in sorted((ROOT/'fixtures').glob('*.json'))),
    *(p.relative_to(ROOT).as_posix() for folder in ('transforms', 'encodings', 'families')
      for p in sorted((ROOT/folder).glob('*.py'))),
)
DECLARATIONS = tuple('NPFormal.' + space + '.' + name for space, group in (
    ('PairedCover', 'interpreted reduced rigid on_source direct hitting predicate_optimum '
                    'semantic_optimum clause_failure pair_failure unate physical_width physical_cost '
                    'profile budget_minimum tag tagged factor_two strict_profile '
                    'packing_bound binary_floor binary_costs hole_strict put_cost selected_iff '
                    'cannot_replace isolated_bound raw_bound narrow binary_upper isolated_optimum repair_minimum'),
    ('PairedCover.Blocks', 'join_left join_right glued weight partition combined tight upper combined_tight '
                           'price Within.smaller Within.step slices lower separate no_mixing optimal_product '
                           'cycle_optimal cycle_product encoded formula_spec product transfer sat_lower'),
    ('PairedCover.FreePair', 'unit_price unit_optimal emitted product attach_price attach_spec project '
                             'cycle_minimum emitted_cycle impossible'),
    ('PairedCover.Small', 'enumerated count truth faithful realizes failure repaired isolated certified '
                          'subsystems rejected finish formula_live append append_price witnessed dual '
                          'strict counted countedDual physical permute_price permute_weight permute_accepts '
                          'permute_optimal move cycle monotone valid0 valid1 valid2 valid3 all_tables '
                          'complete leaf compile minimum'),
    ('PairedCover.Example', 'emitted separated optimum unrepaired'),
    ('PairedCover.Cycle', 'different constants flexible isolated minimum'),
    ('ClauseFrontier', 'agree reduce_spec local_minimum semantic_minimum unate_critical'),
    ('DominationBlock', 'order_minimum edge_minimum diamond_size'),
    ('DominationTag', 'dom_iff tight split prod exact strict one_edge normalized_edges profile '
                      'tag_minimum minimum'),
    ('DecisionTriangle', 'rigid builds recovers reduction edge_count block_minimum normalized_edges minimum'),
) for name in group.split())


def generate():
    return triangle.generate() + local_tables.generate() + (HERE/'Probes.lean.in').read_text(encoding='utf-8')


def program_digest():
    return sha256(generate().encode()).hexdigest()


def subsets(rows):
    for mask in range(1 << len(rows)):
        yield tuple(r for i, r in enumerate(rows) if mask >> i & 1)


def matrix_census():
    """All simple obligations on four slots, including the empty support.

    Repeated obligations cannot lower any of the three coordinates. Represent
    the truth table on all 16 selections by the low 16 bits of an integer.
    """
    budget = sum(1 << j for j in range(16) if j.bit_count() <= 2)
    truth = [sum(1 << j for j in range(16) if j & k) for k in range(16)]
    best = [{}, {}]

    def measure(tape):
        f = 65535
        for support in tape:
            f &= truth[support]
        lengths = [x.bit_count() for x in tape]
        return f, (len(tape), sum(lengths), max(lengths, default=0))

    for xs in subsets(range(16)):
        f, cost = measure(xs)
        for group, key in zip(best, (f, f & budget)):
            group[key] = tuple(map(min, cost, group.get(key, cost)))

    stats = Counter(matrices=65536, predicates=len(best[0]), budget_predicates=len(best[1]))
    clauses = ((), (-1,), (1,), (-2,), (2,), *product((-1, 1), (-2, 2)))
    for tape in subsets(clauses):
        p = CNF(2, tape)
        rows = minimal_rows(p)
        out = routes.build(p, routes.HITTING).target
        ob = tuple(sum(1 << v for v in r) for r in out.sets)
        f, cost = measure(ob)
        assert cost == best[0][f]
        optimal = cost == best[1][f & budget]
        signs = {x for r in rows for x in r}
        unate = all(-x not in signs for x in signs)
        # An admissible repair may clear slots but can set only the requested one.
        def failure(r):
            for w in range(16):
                if w & r or w.bit_count() > 2 or any(not w & s for s in ob if s != r):
                    continue
                if all(any((f & budget) >> v & 1 and not v & ~(w | (1 << i)) for v in range(16))
                       for i in range(4) if r >> i & 1):
                    return True
            return False
        certified = all(failure(r) for r in ob)
        assert (not unate or certified) and (not certified or optimal), (p, ob)
        stats['tapes'] += 1
        stats['unate'] += unate
        stats['certified'] += certified
        stats['budget_optimal'] += optimal
    assert 0 < stats['unate'] <= stats['certified'] <= stats['budget_optimal'] < stats['tapes'] == 512
    return dict(stats)


def inventory(r, source, stats):
    p = r.target
    if r.target_id == routes.DOM:
        targets = set(dominating_models(p))
    else:
        targets = set(set_models(p))
    n = p.parameters['witness_bits']
    if n <= 8:
        assert targets == {w for w in product((False, True), repeat=n) if p.accepts(w)}
        stats['raw_enumerations'] += 1
    stats['inventories'] += 1
    stats['target_models'] += len(targets)
    if r.counting == 'decision_only':
        assert {r.decode(y) for y in targets} == set(source)
        assert all(r.encode(w) in targets and r.decode(r.encode(w)) == w for w in source)
        stats['decision_excess'] += len(targets) > len(source)
    else:
        q = count_factor(r)
        assert len(source) == recover_count(r, len(targets))
        images = set()
        for w, t in product(source, range(q)):
            y = encode_with_tag(r, w, t)
            assert decode_with_tag(r, y) == (w, t) and y not in images
            images.add(y)
        assert images == targets
        if source:
            assert (len(targets) > len(source)) == (q > 1)
            stats['strict_positive' if q > 1 else 'exact_positive'] += 1
    stats['negative'] += not source


def check_prefixes(roster):
    stats = Counter()
    for ok in (False, True):
        inputs = boundary_examples(ok)
        for row in roster:
            src = inputs[row['source']]
            words = tuple(oracle_models(src))
            assert len(words) == int(ok)
            prefix = build_path(row['source'], row['prefix'], src)
            for mode in ('decision', 'exact', 'strict_division'):
                result = routes.through_prefix(prefix, row['target'], contract=mode)
                assert (result.source_id, result.target_id) == (row['source'], row['target'])
                inventory(result, words, stats)
    return dict(stats)


def fixtures():
    yield from cases()
    triples = tuple(product((1, -1), (2, -2), (3, -3)))
    yield from ((3, rows) for rows in subsets(triples))
    yield 4, ((1,), (-2,), (3, 4), (1, 3, 4), (2, -2))
    yield 5, ((-3, 5, -4, 1, 2), (-4, -3, 2, 1), (1, -3, 2, -4), (5, -5))


def check(p, observed, stats):
    def packet(r):
        q = r.target
        if r.target_id == routes.DOM:
            return [q.graph.nvertices, q.threshold, q.graph.edges]
        return [q.universe, len(q.sets), q.threshold, q.sets]

    a, b, e, c, d, f = (routes.build(p, dst, contract=mode) for mode in ('exact', 'strict_division')
                        for dst in routes.TARGETS)
    x = routes.build(p, routes.DOM, contract='decision')
    results = [a, b, c, d, e, f, x]
    expected = [packet(r) for r in results]
    stats['profiles'] += 1
    stats['smaller_than_untrimmed'] += a.target.universe < p.nvars + len(p.clauses)
    pairs = []
    if p.nvars <= 5:
        original = [bits(i, p.nvars) for i in range(1 << p.nvars) if p.accepts(bits(i, p.nvars))]
        for r in results:
            inventory(r, original, stats)
        for w, t in product(original, range(2)):
            exact = [r.encode(w) for r in (a, b, e, x)]
            strict = [encode_with_tag(r, w, t) for r in (c, d, f)]
            back = [r.decode(y) for r, y in zip((a, b, e, x), exact)]
            tags = [v for r, y in zip((c, d, f), strict) for v in decode_with_tag(r, y)]
            pairs.append([w, t, *exact, *strict, *back, *tags])
        stats['lean_tag_pairs'] += len(pairs)
    assert json.dumps(observed) == json.dumps([*expected, pairs]), p


def check_lean(replay):
    stats = Counter()
    samples = list(fixtures())
    for start in range(0, len(samples), 54):
        group = samples[start:start+54]
        values = ','.join(lean_instance(n, rows) for n, rows in group)
        header = f'import {MODULE}\nopen NPFormal\ndef tapes : Array CNF := #[{values}]'
        calls = [f"  PairedProbes.run (tapes[{j}]'(by decide))" for j in range(len(group))]
        for (n, rows), observed in zip(group, replay(header, calls, len(calls)), strict=True):
            check(CNF(n, rows), observed, stats)
    assert stats['decision_excess'] and stats['strict_positive']
    return dict(stats)


def table_formula(n, bits, offset=0):
    """Forbid exactly the zero entries. The truth vector fixes the assignment order."""
    return tuple(tuple(-(j+offset+1) if b else j+offset+1 for j, b in enumerate(a))
                 for a, truth in zip(local_tables.valuations(n), bits, strict=True) if not truth)


def component_samples():
    for n in range(4):
        for truth in local_tables.valuations(1 << n):
            yield n, truth, 0, (True,), False
    # Products exercise two nonempty factors, one empty factor and both empty.
    for left, right in product(local_tables.valuations(4), repeat=2):
        yield 2, left, 2, right, True
    for i in (0, 1, 24, 25, 129, 254, 255):
        for j in (0, 1, 24, 25, 129, 254, 255):
            yield 3, bits(i, 8), 3, bits(j, 8), True


def check_components(replay):
    samples = list(component_samples())
    stats = Counter()
    for start in range(0, len(samples), 36):
        group = samples[start:start+36]
        values = ','.join(f'({lean_instance(n, table_formula(n, a))},{lean_instance(m, table_formula(m, b))})'
                          for n, a, m, b, both in group)
        header = f'import {MODULE}\nopen NPFormal\ndef ts : Array (CNF × CNF) := #[{values}]'
        calls = [f"  PairedProbes.part (ts[{j}]'(by decide)).1 (ts[{j}]'(by decide)).2 {str(both).lower()}"
                 for j, (*_, both) in enumerate(group)]
        for (n, a, m, b, both), observed in zip(group, replay(header, calls, len(calls)), strict=True):
            p = CNF(n+m, table_formula(n, a) + table_formula(m, b, n))
            stats['products' if both else 'tables'] += 1
            if not both:
                local = local_tables.library(n)[a]
                proof, _ = local_tables.certificate(n, a, local)
                stats[proof] += 1
            results = [routes.build(p, dst, contract=mode, componentwise=True)
                       for mode in ('exact', 'strict_division') for dst in (routes.COVER, routes.HITTING)]
            original = [w for i in range(1 << p.nvars) if p.accepts(w := bits(i, p.nvars))]
            assert len(original) == sum(a)*sum(b)
            c, _, d, _ = results
            old = routes.build(p).target
            before, after = old.size, c.target.size
            assert after.sets == before.sets
            assert after.incidences <= before.incidences and after.universe <= before.universe
            stats['improved_products' if both else 'improved_tables'] += after != before
            assert d.target.universe == after.universe+bool(original)
            assert d.target.size.incidences == after.incidences+2*bool(original)
            expected = []
            for r in results:
                inventory(r, original, stats)
                q = r.target
                expected.append([q.universe, len(q.sets), q.threshold, q.sets])
            pairs = []
            for w, t in product(original, range(2)):
                exact = [r.encode(w) for r in results[:2]]
                strict = [encode_with_tag(r, w, t) for r in results[2:]]
                back = [r.decode(y) for r, y in zip(results[:2], exact)]
                tags = [v for r, y in zip(results[2:], strict) for v in decode_with_tag(r, y)]
                pairs.append([w, t, *exact, *strict, *back, *tags])
            stats['lean_tag_pairs'] += len(pairs)
            assert json.dumps(observed) == json.dumps([*expected, pairs]), (n, a, m, b)
    return dict(stats)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for exhaustive verification')
    memory = limit_memory(1450)
    roots = ('maxsat', 'dominating_set', 'set_cover_ilp', 'mixed_radix', 'long_walks')
    roster = list(routes.consumers(registry(), route_registry()))
    assert roster and len(roster) == len({r['id'] for r in roster})
    small = matrix_census()
    larger = census.census()
    with checked_build(ROOT, modules=('DominationCosts', 'PackingExample', 'RelabelBlocks'),
                       inputs=INPUTS, receipts=(),
                       local_roots=(HERE, *(ROOT/'research'/d for d in roots)),
                       namespace=MODULE, generated=generate(),
                       declarations=DECLARATIONS) as (replay, metadata):
        components = check_components(replay)
        stats = check_lean(replay)
        prefixes = check_prefixes(roster)
    report = dict(successful=True, scope='Paired choice slots at a fixed budget and private domination blocks. '
                  'The general matrix comparison fixes the pre-budget predicate. Budget-only bounds use '
                  'repairs, separation certificates, isolation or product decomposition. '
                  'The opt-in component compiler checks all truth tables through three variables. '
                  'The product proof covers arbitrary mixing on the same labels at the summed budget. '
                  'CNF prefixes are fixed, executable correspondence is finite.',
                  generated_sha256=program_digest(), replay=stats, matrix_census=small, three_variables=larger,
                  registered_consumers=roster, prefixes=prefixes, components=components, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, prefixes, small, larger, components, flush=True)


if __name__ == '__main__':
    main()
