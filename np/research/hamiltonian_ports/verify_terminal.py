"""Audit terminal Hamiltonian routes, actual sparse arcs and all three contracts."""

from collections import Counter
from itertools import product
import json

from np.formal.check_sat_subset_sum import bits
from np.graphs import cycles
from np.hamiltonian import cnf_to_directed_cycle, cnf_to_undirected_cycle
from np.lab import oracle_models
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import registry
from np.research.circuits.registered_sat_circuit import lean_cnf
from np.research.exact_one_reverse.compact import compact_sat_to_exact_one
from np.research.lean_checked_replay import checked_build
from np.research.maxsat.clause_frontier import minimal_rows
from np.routing import build_path, route_registry
from np.testing.fixtures import boundary_examples
from . import terminal as compiler
from .terminal import DHC, UHC, DHP, ST, UHP, LP, LC, TSP, ONE
from .verify_registered_sat_suffixes import HERE, LOCAL, ROOT, native_words


RECEIPT = 'results/terminal-hamiltonian-lean.json'
DECLARATIONS = tuple('NPFormal.TerminalPort.' + name for name in (
    'tape_sizes', 'inputWitnesses', 'directed', 'symmetric', 'optionalSymmetric',
    'decisionVia', 'exactVia', 'strictVia', 'pinned_sym', 'terminal_sym', 'optional_sym',
    'counted', 'raw', 'directed_sizes', 'symmetric_sizes', 'terminal_saves', 'critical_empty',
    'shape_reduced', 'comparison', 'local_minimum', 'semantic_minimum', 'raw_minimum',
    'optional_le', 'core_optimum', 'cycle_optimum', 'triple_optimum', 'sizes', 'path_mono',
    'tour_mono', 'optimal', 'fixed_prefix', 'fixed_decision',
)) + tuple('NPFormal.' + name for name in (
    'ClauseFrontier.attained', 'ClauseFrontier.unate_critical',
    'ExactOneWitnesses.exact', 'ExactOneSizes.compact_saves',
    'SatCycleSuffixSizes.path_sizes', 'SatCycleSuffixSizes.fixed_positions',
    'SatCycleSuffixSizes.longest_cycle_sizes', 'SatCycleSuffixSizes.longest_path_sizes',
    'SatCycleSuffixes.directedPath', 'SatCycleSuffixes.undirectedPath',
    'SatCycleSuffixes.fixedPath', 'SatCycleSuffixes.longestPath', 'SatCycleSuffixes.longestCycle',
    'HamiltonianCosts.reduction', 'HamiltonianCosts.zero_one_parameters', 'HamiltonianCosts.metric_parameters',
))
INPUTS = (
    'research/hamiltonian_ports/terminal.py', 'research/hamiltonian_ports/verify_terminal.py',
    'research/hamiltonian_ports/registered_sat_ports.py', 'research/hamiltonian_ports/registered_sat_suffixes.py',
    'research/hamiltonian_ports/verify_registered_sat_suffixes.py', 'research/circuits/registered_sat_circuit.py',
    'research/exact_one_reverse/compact.py', 'research/lean_route_build.py', 'hamiltonian.py',
    'graphs.py', 'tsp.py', 'rubin.py', 'classic_sizes.py', 'formulas.py',
)
ENDS = (DHC, UHC, DHP, ST, UHP, LP, LC, TSP)
MODES = ('decision', 'exact', 'strict_division')


def cases():
    yield from (CNF(0, ()), CNF(0, ((),)), CNF(1, ()), CNF(3, ()), CNF(2, ((), (1, 2))),
                CNF(1, ((1,), (-1,))), CNF(3, ((3, -3), (2, 1, 2), (1,), (1,))),
                CNF(3, ((1, 2), (1, -2))), CNF(3, ((-1, 2), (-2, 3), (-3, 1))),
                CNF(4, ((1, 2, 3, 4),)), CNF(5, ((-5, 1, 4, 2, -3), (4, 2, 1, -5))))
    for n in (1, 2, 3):
        signed = tuple(product(*((i, -i) for i in range(1, n + 1))))
        yield from (CNF(n, (row,)) for row in signed)
        yield CNF(n, signed[:-1])
        yield CNF(n, signed)


def dimensions(p, plan):
    v = compiler.cycle_size(p, plan=plan)
    u = compiler.cycle_size(p, undirected=True, plan=plan)
    d, a, n, m = v.vertices, v.edges, u.vertices, u.edges
    path = [d+1, a] if d >= 2 else [2, 0]
    split = [3*d+1, 2*d+a] if d >= 2 else [2, 0]
    pairs = n*(n-1)//2
    return [[d, a], [n, m], path, path, split, split, [n, m],
            [n, pairs+1], [n, 2*pairs+max(1, n.bit_length())]]


def check_graph(p, strict, record, stats):
    n, rows, variables, triples, dims, actual, edges, pairs = record
    f = CNF(p.nvars + int(strict), minimal_rows(p))
    assert CNF(n, rows) == f
    one = compact_sat_to_exact_one(f).target
    assert (variables, triples) == (one.nvars, list(map(list, one.clauses)))
    assert dims == [dimensions(f, plan) for plan in ('optional', 'terminal', 'pinned')]
    assert actual == (dims[1] if dims[1][1][0] <= 15 else [])
    stats['measured_endpoints'] += len(actual)
    result = compiler.build(p, DHC, contract='strict_division' if strict else 'exact')
    assert tuple(sorted(map(tuple, edges))) == result.target.edges
    assert result.target.size == compiler.cycle_size(f)
    for i, transform in enumerate((cnf_to_directed_cycle, cnf_to_undirected_cycle)):
        ref = transform(f).target
        decision = transform(f, parsimonious=False).target
        compact = compiler.terminal_cycle(f, undirected=bool(i)).target
        for layout, graph in zip(dims, (decision, compact, ref), strict=True):
            assert [graph.nvertices, len(graph.edges)] == layout[i]
        assert decision.nvertices <= compact.nvertices <= ref.nvertices
        assert len(decision.edges) <= len(compact.edges) <= len(ref.edges)
        stats['strict_savings'] += compact.nvertices < ref.nvertices
    expected = []
    if result.target.nvertices <= 45 and p.nvars <= 4:
        for i in range(1 << p.nvars):
            w = bits(i, p.nvars)
            if p.accepts(w):
                for tag in range(1 + int(strict)):
                    tour = encode_with_tag(result, w, tag)
                    assert decode_with_tag(result, tour) == (w, tag)
                    expected.append([i, tag, list(tour), i, tag])
    assert pairs == expected, (p, strict)
    stats['lean_pairs'] += len(pairs)
    stats['lean_graphs'] += 1


def endpoint_size(k, p):
    if k == ONE:
        return [p.nvars, len(p.clauses)]
    if k == TSP:
        return [p.nvertices, p.parameters['integer_payload_bits']]
    graph = getattr(p, 'graph', p)
    if k in (LP, LC):
        assert p.threshold == graph.nvertices
        assert p.minimum == max(3 if k == LC else 1, p.threshold)
    if k == ST:
        assert (p.start, p.end) == (0, graph.nvertices-1)
    return [graph.nvertices, len(graph.edges)]


def inventory(result, originals, stats):
    k, target = result.target_id, result.target
    assert target.size == result.predicted_size
    order = endpoint_size(k, target)[0]
    decision = result.counting == 'decision_only'
    if not decision:
        factor = count_factor(result)
        images = set()
        for w in originals:
            for tag in range(factor):
                y = encode_with_tag(result, w, tag)
                assert y not in images and decode_with_tag(result, y) == (w, tag)
                images.add(y)
        stats['python_pairs'] += len(images)
    cap = 12 if k == ONE else (100 if k in (DHC, UHC, LC, TSP) else 25)
    if order > cap:
        stats['beyond_inventory_cap'] += 1
        return
    if k == ONE:
        models = oracle_models(target)
    elif k == DHC:
        models = cycles(target)
    else:
        models = native_words(k, target)
    actual = set(models)
    assert bool(actual) == bool(originals)
    if decision:
        assert all(result.decode(w) in originals for w in actual)
        stats['decision_excess'] += len(actual) > len(originals)
    else:
        assert actual == images
        assert recover_count(result, len(actual)) == len(originals)
        stats['strict_positive'] += bool(originals) and len(actual) == 2*len(originals)
    stats['complete_yes' if actual else 'complete_no'] += 1


def prefix_checks(roster, stats):
    for positive in (False, True):
        inputs = boundary_examples(positive)
        prefixes = {}
        for item in roster:
            src, dst = item['source'], item['target']
            key = src, tuple(item['prefix'])
            if key not in prefixes:
                prefixes[key] = build_path(*key, inputs[src])
            prefix = prefixes[key]
            originals = tuple(oracle_models(prefix.source))
            assert len(originals) == int(positive)
            metric = item['suffix'][-1] == 'H05'
            for mode in MODES:
                r = compiler.through_prefix(prefix, dst, contract=mode, metric=metric)
                assert (r.source_id, r.target_id) == (src, dst)
                strict = mode == 'strict_division'
                p = prefix.target
                f = CNF(p.nvars+int(strict), minimal_rows(p))
                reference = CNF(f.nvars, p.clauses)
                plan = 'optional' if mode == 'decision' else 'terminal'
                if dst == ONE:
                    one = compact_sat_to_exact_one(f).target
                    assert r.target == one
                else:
                    index = ENDS.index(dst) + int(metric)
                    ours = endpoint_size(dst, r.target)
                    assert ours == dimensions(f, plan)[index]
                    before = dimensions(reference, 'optional' if mode == 'decision' else 'pinned')[index]
                    assert all(x <= y for x,y in zip(ours, before, strict=True))
                inventory(r, originals, stats)
                stats['prefix_profiles'] += 1


def direct_checks(stats):
    for p in (CNF(0, ()), CNF(0, ((),)), CNF(1, ((-1,),)), CNF(2, ((1, 2),)),
              CNF(2, ((1, 2), (1, -2))), CNF(3, ((-1,), (1, 2), (-3, 3)))):
        originals = tuple(oracle_models(p))
        for dst in (*ENDS, ONE):
            for mode in MODES:
                for metric in ((False, True) if dst == TSP else (False,)):
                    result = compiler.build(p, dst, contract=mode, metric=metric)
                    inventory(result, originals, stats)
                    stats['direct_profiles'] += 1
    # Exercise every conjunction of the eight sign patterns. Check physical
    # sizes and every forward and inverse pair, including both independent tags.
    triples = tuple(product((1, -1), (2, -2), (3, -3)))
    for mask in range(256):
        p = CNF(3, tuple(row for i,row in enumerate(triples) if mask & (1 << i)))
        originals = tuple(oracle_models(p))
        assert len(originals) == 8 - mask.bit_count()
        for mode in MODES:
            r = compiler.build(p, DHC, contract=mode)
            inventory(r, originals, stats)
            stats['ternary_profiles'] += 1


def main():
    memory = limit_memory(1450)
    stats = Counter()
    name = 'AuditedTerminalPorts'
    with checked_build(ROOT, modules=('TerminalProbes',), inputs=INPUTS,
                       receipts=('results/maxsat-clause-frontier-lean.json',),
                       local_roots=(HERE, *(ROOT/'research'/d for d in (*LOCAL, 'mixed_radix', 'long_walks'))),
                       namespace=name, generated='import TerminalProbes\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        samples = list(cases())
        calls = [f'  TerminalProbes.probe "p{i}" ({lean_cnf(p)})' for i,p in enumerate(samples)]
        records = replay(f'import {name}\nopen NPFormal', calls, 6)
        for p, pair in zip(samples, records, strict=True):
            for strict, observed in zip((False, True), pair, strict=True):
                check_graph(p, strict, observed, stats)
        roster = list(compiler.consumers(registry(), route_registry()))
        direct_checks(stats)
        prefix_checks(roster, stats)
        assert stats['prefix_profiles'] == 6*len(roster)
        assert all(stats[k] for k in ('decision_excess', 'strict_positive', 'lean_pairs',
                                      'complete_no', 'complete_yes', 'strict_savings'))
    report = dict(successful=True, scope='Fixed bijective CNF prefix. Compare mutual subsumption, '
                  'or equivalent tapes with critical words, using the specified guarded port layouts, '
                  'independent tags, and registered graph suffixes. Python correspondence is finite. '
                  'Inventory caps are 12 bits for triples, 25 vertices for paths and 100 for cycles and TSP.',
                  registered_consumers=roster, replay=dict(stats), memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(dict(stats), flush=True)


if __name__ == '__main__':
    main()
