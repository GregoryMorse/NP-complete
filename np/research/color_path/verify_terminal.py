"""Audit the ternary coloring bounds and replay both finite searches.

The optional SAT backend is required to regenerate the complete record.
Lean proves both finite counting exclusions. The external searches provide
independent regression evidence.
"""

from itertools import product
import json
from pathlib import Path

from np.optimality.memory import limit_memory, peak_memory
from np.research.lean_checked_replay import checked_build
from np.research.color_path import terminal, terminal_crosscheck

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = 'AuditedTernaryColor'
RECEIPT = 'results/color-terminal-lean.json'
INPUTS = (
    'research/color_path/terminal.py', 'research/color_path/terminal_crosscheck.py',
    'research/color_path/verify_terminal.py', 'research/lean_route_build.py',
    'research/graph_deletion/lean_replay.py', 'research/graph_deletion/verify_fan.py',
    'optimality/memory.py',
)
DECLARATIONS = tuple('TernaryColor.' + name for name in (
    'movable exists_color extend_perm extend_unique inventory_spec Uniform.decision '
    'legal_put available peel Decision.peel factor Uniform.shrink '
    'full_port pinned port_bound degree_bound dense_cost fresh sparse_or_dense '
    'canonical back move_laws injection names switch_count simple_clean size_clean '
    'supplied strip project_law recode Decision.canonical Uniform.canonical '
    'code_size bounded bit_compatible bit_words bit_possible mask_impossible '
    'three0 three1 impossible_three vertex_minimum sum_parts core_as_subset '
    'eight_degrees four_patterns paint_inside shade_free always_open nine_four nine '
    'CheckFour CheckFive liftFour liftFive uniform_minimum finite_cutoff '
    'fits_three decision_table exact_table third_color decision_solution exact_solution '
    'strict_solution oriented nonuniform upper decision_optimum exact_vertex_optimum '
    'Packed.geom Packed.repeat_eq Packed.test_tile Packed.blocks_bounded Packed.test_blocks '
    'Packed.test_stripe Packed.bit_column Packed.bit_covered Packed.bit_budget Packed.consequence '
    'Packed.variable_color Packed.classify Packed.open_color Packed.allowed Packed.linked '
    'Packed.at_least_two Packed.choose_contacts Packed.link_cost Packed.verified Packed.counts '
    'Packed.proved Packed.strict_vertex_minimum Packed.four_exact '
    'Packed.Five.port_bit Packed.Five.roll_bit Packed.Five.exclude Packed.Five.frontOk '
    'Packed.Five.checked Packed.Five.pick_core Packed.Five.profile Packed.Five.port_length '
    'Packed.Five.owners Packed.Five.counts Packed.Five.uneven Packed.Five.proved '
    'Packed.complete Packed.uniform_edges Packed.strict_optimum Packed.exact_optimum'
).split())
CASES = (
    ('decision', 'fourNodes decisionEdges', (0, 1, 1, 4, 1, 2, 3, 5)),
    ('exact', 'fourNodes exactEdges', (1, 0, 1, 1, 1, 1, 1, 1)),
    ('strict_division', 'fiveNodes exactEdges', (3, 0, 3, 3, 3, 3, 3, 3)),
)


def replay_graphs(replay):
    calls = [f'probe "{mode}" {args}' for mode, args, _ in CASES]
    views = replay(f'import {MODULE}\nopen TernaryColor', calls, 3)
    result = {}
    for (mode, _, expected), (vertices, graph, words) in zip(CASES, views, strict=True):
        bad, n, edges = terminal.construction(mode)
        assert sorted(vertices) == list(range(6, n + 6))
        assert tuple(map(tuple, graph)) == edges
        counts = terminal.inventory(n, edges)
        assert counts == expected and counts[terminal.ROWS.index(bad)] == 0
        for row, output, size in zip(terminal.ROWS, words, counts, strict=True):
            actual = set()
            for tail in product(range(3), repeat=n):
                w = terminal.PINS + row + tail
                if all(w[i] != w[j] for i, j in edges):
                    actual.add(tuple(w[v] for v in vertices))
            assert len(output) == len(actual) == size and set(map(tuple, output)) == actual
        result[mode] = dict(private=n, edges=len(edges), forbidden=bad, counts=counts)
    return result


def searches():
    import pysat

    census = {}
    for n, expected in enumerate(((0, 0), (0, 0), (0, 0), (36, 88), (246, 36)), 1):
        for bad, hits in zip(terminal.BAD, expected, strict=True):
            stats = terminal.census(n, bad)
            assert stats['decision'] == hits
            census[f'{n}-{"".join(map(str, bad))}'] = dict(stats)
    exclusions = []
    for n, mode, budget in ((3, 'decision', None), (4, 'decision', 8),
                            (4, 'strict', None), (4, 'exact', 10)):
        for bad in terminal.BAD:
            terminal_crosscheck.check(n, bad, mode, budget)
            exclusions.append(dict(private=n, mode=mode, budget=budget, forbidden=bad))
    cores = []
    for bad, expected in zip(terminal.BAD, ((27, 3240), (15, 1800)), strict=True):
        result = terminal_crosscheck.check(5, bad, 'cores', 10)
        assert result == expected
        cores.append(dict(forbidden=bad, orbits=result[0], labeled=result[1]))
    return dict(python_sat=pysat.__version__, solver='cadical195', census=census,
                unsatisfiable=exclusions, nonuniform_five_vertex_graphs=cores)


def main():
    if not __debug__:
        raise RuntimeError('Assertions required for complete terminal checks')
    memory = limit_memory(1700)
    with checked_build(ROOT, modules=('PackFiveMinimum',), inputs=INPUTS, receipts=(),
                       local_roots=(HERE,), namespace=MODULE, generated='import PackFiveMinimum\n',
                       declarations=DECLARATIONS) as (replay, metadata):
        graphs = replay_graphs(replay)
        print(graphs, flush=True)
        checks = searches()
        print(checks['nonuniform_five_vertex_graphs'], flush=True)
    report = dict(successful=True, scope='One ternary clause with three distinct Boolean ports, '
                  'one orientation per port, three fixed pins and arbitrary private wiring.',
                  kernel_minima=dict(decision=dict(private=4, edges=9), exact=dict(private=4, edges=11),
                                     strict_division=dict(private=5, edges=11)),
                  kernel_open=[],
                  graphs=graphs, independent_checks=checks, memory=memory,
                  peak_job_commit_bytes=peak_memory(), **metadata)
    (ROOT / RECEIPT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(len(DECLARATIONS), 'declarations', peak_memory(), 'peak bytes')


if __name__ == '__main__':
    main()
