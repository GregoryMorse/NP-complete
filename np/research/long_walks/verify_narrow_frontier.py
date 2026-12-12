"""Replay the three exact LW02 width-three routes and the independent tag."""

from collections import Counter
from itertools import combinations, product
import json

from np.families.walks import LongestWalk
from np.graphs import Graph
from np.lab import models, oracle_models
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import cnf_to_3cnf, count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.lean_checked_replay import checked_build
from np.research.mixed_radix import guarded_prefix
from np.transforms.walks import longest_walk_to_cnf

from . import narrow_frontier as portfolio
from . import verify_walk_live as live
from .verify_registered_walk_routes import RECEIPT as REGISTERED, expected_branch


ROOT = live.ROOT
RECEIPT = 'results/long-walk-narrow-frontier-lean.json'
WITNESS_ORDER = 3
DECLARATIONS = tuple('NPFormal.' + name for name in (
    'GuardedDecisionPrefix.row_strengthen', 'GuardedDecisionPrefix.tape_strengthen',
    'GuardedDecisionPrefix.asExact', 'PairGuardCheck.sound', 'PairGuardCheck.compile',
    'OneHotPrefixGuards.raw_tape', 'OneHotPrefixGuards.guarded_rows',
    'OneHotPrefixCosts.row_gap', 'OneHotPrefixCosts.lost_positive', 'OneHotPrefixCosts.tape_gap',
    'OneHotNarrowComparison.actual_excess', 'OneHotNarrowComparison.target_width',
    'OneHotNarrowComparison.front_gap',
    'WalkGuardedPrefix.live_guard', 'WalkGuardedPrefix.branch_guard',
    'WalkGuardedPrefix.path', 'WalkGuardedPrefix.cycle',
    'WalkNarrowFrontier.guarded_gap', 'WalkNarrowFrontier.full_gap',
    'WalkNarrowFrontier.compact_minimum', 'WalkNarrowFrontier.frontier_spec',
    'WalkNarrowFrontier.tagged', 'WalkNarrowFrontier.tagged_minimum',
    'CNFIndependentTag.size_add', 'CNFIndependentTag.count_factor',
    'DecisionPrefix.unequal_example', 'DecisionPrefix.no_uniform_factor_example',
))
INPUTS = (
    'research/long_walks/narrow_frontier.py', 'research/long_walks/verify_narrow_frontier.py',
    'research/mixed_radix/guarded_prefix.py', 'reductions.py', 'transforms/walks.py',
)


def graph(n, edges=()):
    return Graph(n, edges, False)


def chain(n, cyclic):
    edges = tuple((i, i + 1) for i in range(n - 1))
    return graph(n, edges + (((0, n - 1),) if cyclic else ()))


def sources():
    for cyclic in (False, True):
        source_id = 'longest-cycle' if cyclic else 'longest-path'
        fixtures = (
            (graph(0), -3), (graph(1), -3), (graph(3), 1), (graph(15), 1),
            (chain(3, False), 3), (chain(3, True), 3), (chain(4, cyclic), 4),
            (chain(4, cyclic), 3), (chain(5, cyclic), 5), (chain(5, cyclic), 6),
            (graph(6, ((0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5))), 4),
            (graph(5, ((0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4))), 4),
        )
        for g, k in fixtures:
            yield LongestWalk(g, k, source_id)


def guard_fixtures():
    def mutex(row):
        return tuple((-x, -y) for x, y in combinations(row, 2))

    positive = (1, 2, 3, 4)
    mixed = (-1, 2, -3, 4, -5)
    duplicate = (1, 1, -2, 3, 4)
    return (
        CNF(0, ()), CNF(0, ((),)), CNF(4, (positive,)), CNF(4, (positive, *mutex(positive))),
        CNF(6, (mixed, *mutex(mixed))), CNF(4, (duplicate, *mutex(duplicate))),
        CNF(4, (duplicate, *mutex(duplicate)[1:])),
        CNF(3, tuple(product(*((-i, i) for i in range(1, 4))))),
    )


def lean_cnf(f):
    def literals(row):
        return '[' + ','.join(f'{{index := {abs(x)-1}, positive := {live.truefalse(x>0)}}}' for x in row) + ']'
    return f'{{n := {f.nvars}, clauses := [' + ','.join(map(literals, f.clauses)) + ']}'


def cnf_packet(f):
    return dict(n=f.nvars, clauses=list(map(list, f.clauses)))


def check_guard(f, observed, stats):
    certified = guarded_prefix.has_pair_guards(f)
    assert observed['guard'] == certified
    before = set(models(f))
    short = cnf_to_3cnf(f, parsimonious=False)
    after = set(models(short.target))
    assert bool(before) == bool(after)
    if not certified:
        try:
            guarded_prefix.build(f)
        except ValueError:
            pass
        else:
            raise AssertionError('missing guards accepted')
        stats['rejected_guards'] += 1
        if f == CNF(4, ((1, 2, 3, 4),)):
            assert (len(before), len(after)) == (15, 24)
            assert len(after) % len(before)
            stats['nonuniform_controls'] += 1
        return
    r = guarded_prefix.build(f)
    assert observed['target'] == cnf_packet(r.target)
    assert r.target == short.target and count_factor(r) == 1
    assert {r.encode(a) for a in before} == after and len(before) == len(after)
    assert all(r.encode(r.decode(a)) == a for a in after)
    expected = sorted([list(a), list(r.encode(a)), list(a)] for a in before)
    assert sorted(observed['pairs']) == expected
    stats['certified_guards'] += 1
    stats['guard_pairs'] += len(expected)


def check_profile(p, observed, stats):
    raw = longest_walk_to_cnf(p).target
    assert observed['raw'] == cnf_packet(raw), p
    assert observed['pairGuard'] == guarded_prefix.has_pair_guards(raw)
    branches = expected_branch(p)
    case = portfolio.plans(p)
    n = p.graph.nvertices
    if n > 6:
        assert not p.graph.edges
        # With no edges, the only possible original witnesses are singletons.
        words = [(v,) for v in range(n)] if p.minimum == 1 else []
    else:
        words = sorted(oracle_models(p))
    sizes = {name: portfolio.size(r) for name, r in case.items()}
    for (name, r), row in zip(case.items(), observed['menu'], strict=True):
        assert row['recipe'] == name and row['size'] == list(sizes[name])
        assert row['exact']['target'] == cnf_packet(r.target) and r.target.is_3cnf
        assert count_factor(r) == 1
        exact = set(models(r.target))
        assert exact == {r.encode(w) for w in words} and len(exact) == len(words)
        assert all(r.encode(r.decode(w)) == w for w in exact)
        expect = sorted([list(w), list(r.encode(w)), list(w)] for w in words)
        small = p.graph.nvertices <= WITNESS_ORDER
        assert sorted(row['exact']['witnesses']) == (expect if small else [])
        lifted = portfolio.factor_two(r)
        assert count_factor(lifted) == 2
        assert row['tagged']['target'] == cnf_packet(lifted.target)
        assert tuple(row['tagged']['size']) == (sizes[name][0] + 1, *sizes[name][1:])
        tagged = set(models(lifted.target))
        assert recover_count(lifted, len(tagged)) == len(words)
        assert not words or len(tagged) > len(exact)
        assert tagged == {encode_with_tag(lifted, w, tag) for w in words for tag in (0, 1)}
        assert all(encode_with_tag(lifted, *decode_with_tag(lifted, v)) == v for v in tagged)
        expect_tag = sorted([list(w), bool(tag), list(encode_with_tag(lifted, w, tag)), list(w), bool(tag)]
                            for w in words for tag in (0, 1))
        assert sorted(row['tagged']['pairs']) == (expect_tag if small else [])
        stats['exact_pairs'] += len(exact)
        stats['tagged_pairs'] += len(tagged)
        stats['lean_pairs'] += (len(exact) + len(tagged)) if small else 0
        stats['strict_positive'] += bool(exact)
        stats['target_inventories'] += 2
    stats['positive' if words else 'negative'] += 1
    stats[f'branch_{branches}'] += 1
    if branches == 'live':
        assert observed['pairGuard']
        h, gap = portfolio.row_totals(p)
        n, m, l, k = sizes['compact']
        assert sizes['guarded'] == (n, m + gap, l + 2 * gap, k)
        assert sizes['full'] == (n, m + gap + 2 * h, l + 2 * gap + 4 * h, k)
        assert observed['live'] == [h, gap, list(portfolio.frontier(sizes))]
        stats['strict_dominance'] += gap > 0
        stats['guarded_ties'] += h > 0 and gap == 0
        stats['thin_saves_over_full'] += h > 0
    else:
        assert observed['live'] is None
    return sizes


def main():
    memory = limit_memory(1450)
    namespace = 'AuditedWalkNarrowFrontier'
    program = f'import WalkNarrowProbes\nnamespace {namespace}\nend {namespace}\n'
    prelude = f'import {namespace}\nopen NPFormal'
    stats = Counter()
    fixtures = list(sources())
    examples = {}
    with checked_build(ROOT, modules=('WalkNarrowProbes',), inputs=INPUTS, receipts=(REGISTERED, live.RECEIPT),
                       local_roots=(live.HERE, ROOT/'research/mixed_radix',
                                    *(ROOT/'research'/p for p in (*live.LOCAL, 'hamiltonian_ports',
                                                                  'exact_cover_columns/formal'))),
                       namespace=namespace, generated=program, declarations=DECLARATIONS) as (replay, metadata):
        guards = guard_fixtures()
        guard_inputs = prelude + '\ndef guardCases : Array CNF := #[' + ','.join(map(lean_cnf, guards)) + ']'
        calls = [f"  WalkNarrowProbes.guard (guardCases[{i}]'(by decide))" for i in range(len(guards))]
        for f, row in zip(guards, replay(guard_inputs, calls, 8), strict=True):
            check_guard(f, row, stats)
        for p in fixtures:
            n = p.graph.nvertices
            call = (f'  WalkNarrowProbes.profile {live.truefalse(p.cyclic)} {n} '
                    f'{live.mask(p)} {max(0,p.threshold)} {WITNESS_ORDER}')
            row, = replay(prelude, [call], 1)
            sizes = check_profile(p, row, stats)
            if 4 <= n <= 5 and p.threshold == n and p.graph == chain(n, p.cyclic):
                examples[f'{p.kind}-{n}'] = sizes
        assert all(stats[k] for k in ('rejected_guards', 'nonuniform_controls', 'strict_positive', 'negative',
                                      'guarded_ties', 'strict_dominance', 'thin_saves_over_full',
                                      'branch_order', 'branch_singleton', 'branch_rank', 'branch_component',
                                      'branch_forest', 'branch_live'))
    report = dict(successful=True, scope='Live LW02 width-three native, guarded and full exact-prefix '
                  'routes, with exact count and independent factor-two references. The dispatcher '
                  'uses native fallback off the live branch for the guarded route. Bounded replay '
                  'compares the Python output and checks complete target inventories.',
                  source_profiles=len(fixtures), guard_profiles=len(guards),
                  lean_walk_witness_order=WITNESS_ORDER, replay=dict(stats),
                  examples=examples, memory=memory, peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(stats, flush=True)


if __name__ == '__main__':
    main()
