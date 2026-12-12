"""Replay the Hamiltonian cycle compositions and audit their Lean declarations."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from np.families.walks import LongestWalk, models
from np.graphs import Graph, brute_cycles
from np.optimality.memory import limit_memory, peak_memory
from np.research.graph_deletion.lean_replay import AXIOMS, DECLARATIONS, FORBIDDEN
from np.research.graph_deletion.verify_fan import compile_proof_closure, local_proof_closure
from np.research.hamiltonian_cycle_paths.undirected_replay import check_witnesses
from np.research.hamiltonian_cycle_paths.verify import complete_graph, small_graphs
from np.research.hamiltonian_guarded_ports.verify import lean_records
from np.routing import build_route, route_registry
from np.transforms.walks import hamiltonian_to_longest_walk


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = ('SpanningLongestCycle', 'SplitCycleDestinations', 'CycleThresholdMinimum')
ROUTES = {
    'C03-dhc-tsp': ('H02', 'H05Z'),
    'CREF-metric-dhc-tsp': ('H02', 'H05'),
    'C10-directed-hamiltonian-cycle-longest-cycle': ('H02', 'LW01-longest-cycle'),
}


def bounded_tours(n, budget, weight):
    """Enumerate feasible rooted, reversal-normalized tours by weight."""
    if n < 3:
        return
    floor = min(weight(u, v) for u in range(n) for v in range(u+1, n))
    stack = [((0,), 0)]
    while stack:
        word, spent = stack.pop()
        if len(word) == n:
            if word[1] < word[-1] and spent + weight(word[-1], 0) <= budget:
                yield word
            continue
        remaining = n - len(word)
        for v in range(1, n):
            if v not in word:
                cost = spent + weight(word[-1], v)
                if cost + remaining * floor <= budget:
                    stack.append((word + (v,), cost))


def cycle_tours(p):
    assert p.cyclic and p.minimum == max(p.graph.nvertices, 3)
    graph = p.graph
    edges = set(graph.edges)
    return set(bounded_tours(graph.nvertices, 0,
                             lambda u, v: tuple(sorted((u, v))) not in edges))


def read_tsp(target, packet):
    n, bits, budget, capacity, pairs, payload, table = packet.split('|')
    params = target.parameters
    assert tuple(map(int, (n, bits, budget, capacity, pairs, payload))) == tuple(
        params[key] for key in ('n_v', 'b_w', 'B', 'b_B', 'm_e', 'integer_payload_bits'))
    assert tuple(int(w) for w in table.split(',') if w) == tuple(w for row in target.weights for w in row)


def read_cycle(target, packet):
    n, threshold, tape = packet.split('|')
    assert (int(n), int(threshold)) == (target.graph.nvertices, target.threshold)
    edges = tuple(sorted(tuple(map(int, e.split(':'))) for e in tape.split(',') if e))
    assert edges == target.graph.edges


def replay(executable, work):
    header = """import SplitCycleDestinations
import SplitArcTape
open NPFormal

def weights (g : WeightedTours.Instance) : String :=
  let indices := List.finRange g.n
  let tape := indices.flatMap (fun u => indices.map (fun v => toString (g.weight u v)))
  s!"{g.n}|{g.weightBits}|{g.budget}|{g.budgetBits}|{WeightedTours.pairs g}|{WeightedTours.payload g}|" ++
    String.intercalate "," tape

def cycleGraph (g : SpanningLongestPath.Instance) : String :=
  let tape := (FiniteGraphCounts.edges g.adjacent).map (fun (u,v) => s!"{u.val}:{v.val}")
  s!"{g.n}|{g.minimum}|" ++ String.intercalate "," tape

def splitFixture (n : Nat) (arcs : List (Fin n × Fin n)) : String :=
  let g : DirectedSplit.Instance := ⟨n,SplitArcTape.edgeAdj arcs⟩
  weights (SplitCycleDestinations.tspTarget true g) ++ ";" ++
    weights (SplitCycleDestinations.tspTarget false g) ++ ";" ++
    cycleGraph (SplitCycleDestinations.longestTarget g)

def directFixture (n : Nat) (edges : List (Fin n × Fin n)) : String :=
  cycleGraph (SpanningLongestCycle.target ⟨n,false,
    fun u v => SplitArcTape.edgeAdj edges u v || SplitArcTape.edgeAdj edges v u⟩)
"""
    registered = {row['id']: row for row in route_registry()['routes']}
    for name, recipe in ROUTES.items():
        assert tuple(registered[name]['steps']) == recipe and registered[name]['counting'] == 'bijective'
    directed = tuple(small_graphs(True, 3)) + (
        Graph(4, ()), Graph(4, ((0,1),(1,2),(2,3),(3,0))),
        complete_graph(4, True), complete_graph(5, True),
    )
    composed_fixtures = []
    composed_count = composed_false = 0
    reversed_rejections = 0
    for graph in directed:
        ordinary, metric, longest = (build_route(name, graph) for name in ROUTES)
        source = set(brute_cycles(graph))
        outputs = ordinary.target, metric.target, longest.target
        for route in (ordinary, metric):
            p = route.target
            target = set(bounded_tours(p.nvertices, p.budget, lambda u, v: p.weights[u][v]))
            check_witnesses(route, source, target)
        paths = cycle_tours(longest.target)
        check_witnesses(longest, source, paths)
        assert set(models(longest.target)) == paths
        for w in paths:
            reverse = w[:1] + w[:0:-1]
            assert all(not target.accepts(reverse) for target in outputs)
            reversed_rejections += len(outputs)
        composed_count += len(source)
        composed_false += not source
        composed_fixtures.append((outputs,
                                  f'#eval IO.println (splitFixture {graph.nvertices} {list(graph.edges)})'))

    direct_fixtures = []
    direct_count = direct_false = 0
    undirected = (*small_graphs(False, 4), complete_graph(5, False))
    for graph in undirected:
        reduction = hamiltonian_to_longest_walk(graph, cyclic=True)
        source = set(brute_cycles(graph))
        target = cycle_tours(reduction.target)
        check_witnesses(reduction, source, target)
        assert set(models(reduction.target)) == target
        direct_count += len(source)
        direct_false += not source
        direct_fixtures.append((reduction.target,
                                f'#eval IO.println (directFixture {graph.nvertices} {list(graph.edges)})'))

    weight_entries = 0
    batch_size = 12
    for offset in range(0, len(composed_fixtures), batch_size):
        batch = composed_fixtures[offset:offset+batch_size]
        for (zero_one, metric, longest), line in lean_records(
                executable, work, 'SplitCycleDestinationsReplay.lean', header, batch):
            first, second, third = line.split(';')
            read_tsp(zero_one, first)
            read_tsp(metric, second)
            read_cycle(longest, third)
            weight_entries += zero_one.nvertices**2 + metric.nvertices**2
    for target, line in lean_records(executable, work, 'DirectCycleDestinationsReplay.lean', header, direct_fixtures):
        read_cycle(target, line)
    with_isolate = Graph(4, ((0,1),(0,2),(1,2)), False)
    assert LongestWalk(with_isolate, 3, 'longest-cycle').accepts((0,1,2))
    assert not hamiltonian_to_longest_walk(with_isolate, cyclic=True).target.accepts((0,1,2))
    assert composed_count > 1 and composed_false > 1 and direct_count > 1 and direct_false > 1
    return dict(composed_graphs=len(directed), composed_cycles=composed_count, composed_false=composed_false,
                direct_graphs=len(undirected), direct_cycles=direct_count, direct_false=direct_false,
                compared_weight_entries=weight_entries, reversal_rejections=reversed_rejections,
                threshold_counterexamples=1)


def main():
    memory = limit_memory(1024)
    formal = ROOT / 'formal'
    local = formal / '.lake/elan'
    pin = formal / 'lean-toolchain'
    pin_text = pin.read_text(encoding='utf-8').strip()
    release = pin_text.replace('/', '--').replace(':', '---')
    elan = Path(os.environ.get('ELAN_HOME', local if local.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    paths = HERE.parent / 'hamiltonian_cycle_paths'
    guarded = HERE.parent / 'hamiltonian_guarded_ports'
    closure = local_proof_closure((*MODULES, 'SplitArcTape'), (HERE, paths, formal, formal / 'vendor/palomar'))
    tracked = tuple(path for _, path in closure) + (
        Path(__file__), pin, ROOT / 'graphs.py', ROOT / 'tsp.py', ROOT / 'hamiltonian.py',
        ROOT / 'routes.json', ROOT / 'reductions.json', ROOT / 'routing.py', ROOT / 'formulas.py',
        ROOT / 'classic.py', ROOT / 'encodings/size_maps.py', ROOT / 'transforms/walks.py',
        ROOT / 'families/walks.py', ROOT / 'optimality/memory.py', paths / 'verify.py',
        paths / 'undirected_replay.py', guarded / 'verify.py',
        HERE.parent / 'graph_deletion/lean_replay.py', HERE.parent / 'graph_deletion/verify_fan.py',
    )

    def hashes():
        return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in tracked}

    before = hashes()
    declarations = []
    for name in MODULES:
        source = (HERE / f'{name}.lean').read_text(encoding='utf-8')
        assert not FORBIDDEN.search(source), name
        source = re.sub(r"(?m)^(?:(?:@\[[^\]\n]+\]|noncomputable)[ \t]+)+", "", source)
        declarations.extend(f'NPFormal.{name}.{field}' for field in DECLARATIONS.findall(source))
    scratch = ROOT / 'tmp'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='cycle-destinations-audit-', dir=scratch) as temporary:
        work = Path(temporary)
        compile_proof_closure(executable, work, closure)
        audit = work / 'CycleDestinationsAudit.lean'
        audit.write_text(''.join(f'import {name}\n' for name in MODULES)
                         + ''.join(f'#print axioms {name}\n' for name in declarations), encoding='utf-8')
        result = subprocess.run([str(executable), '-j', '1', '-s', '8192', audit.name], cwd=work,
                                env=dict(os.environ, LEAN_PATH=str(work)), capture_output=True,
                                text=True, encoding='utf-8', timeout=120)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        pairs = AXIOMS.findall(result.stdout)
        axioms = {name: sorted(a.strip() for a in raw.split(',') if a.strip()) for name, raw in pairs}
        assert len(declarations) == len(pairs) == len(axioms) and set(axioms) == set(declarations)
        assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())
        checked = replay(executable, work)
    assert before == hashes()
    report = dict(successful=True, toolchain=pin_text, sha256=before, audited_declarations=axioms,
                  routes=list(ROUTES), route_steps=ROUTES, replay=checked,
                  memory=memory, peak_job_commit_bytes=peak_memory())
    receipt = ROOT / 'results/hamiltonian-cycle-destinations-lean.json'
    receipt.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8', newline='\n')
    print(f'{len(axioms)} declarations checked. Replay {checked}. Peak {report["peak_job_commit_bytes"]} bytes.')


if __name__ == '__main__':
    main()
