"""Verify the fixed-endpoint closure and its registered route consumers."""

from hashlib import sha256
from itertools import permutations
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from np.families.models import STPath
from np.families.walks import models
from np.graphs import Graph, brute_cycles, canonical_cycle
from np.optimality.memory import limit_memory, peak_memory
from np.research.graph_deletion.lean_replay import AXIOMS, DECLARATIONS, FORBIDDEN
from np.research.graph_deletion.verify_fan import compile_proof_closure, local_proof_closure
from np.research.hamiltonian_cycle_destinations.verify import bounded_tours, cycle_tours, read_tsp
from np.research.hamiltonian_cycle_paths.undirected_replay import canonical_paths, check_witnesses
from np.research.hamiltonian_cycle_paths.verify import complete_graph, small_graphs
from np.research.hamiltonian_guarded_ports.verify import lean_records
from np.routing import build_route, route_registry
from np.rubin import brute_paths
from np.transforms.paths import st_path_to_cycle


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = ('FreshLastCycle', 'RootedLastCycle', 'FixedPathArcMask', 'FixedPathCycle',
           'PinPermutation', 'FixedPathArcProbes', 'FixedPathArcMinimum',
           'FixedPathArcCounts', 'FixedPathArcFrontier', 'FixedPathRoutes')
CLOSURE = 'K25-st-dhc'
ROUTES = {
    'C10-st-directed-hamiltonian-path-undirected-hamiltonian-cycle': (CLOSURE, 'H02'),
    'C10-st-directed-hamiltonian-path-tsp': (CLOSURE, 'H02', 'H05Z'),
    'C10-st-directed-hamiltonian-path-directed-hamiltonian-path': (CLOSURE, 'K25-dhc-dhp'),
    'C10-st-directed-hamiltonian-path-undirected-hamiltonian-path': (CLOSURE, 'K25-dhc-uhp'),
    'C10-st-directed-hamiltonian-path-longest-path': (CLOSURE, 'K25-dhc-uhp', 'LW01-longest-path'),
    'C10-st-directed-hamiltonian-path-longest-cycle': (CLOSURE, 'H02', 'LW01-longest-cycle'),
}


def graph_inputs():
    for graph in small_graphs(True, 3):
        for start in range(graph.nvertices):
            for finish in range(graph.nvertices):
                yield STPath(graph, start, finish)
    for n in (4, 5):
        graph = complete_graph(n, True)
        yield STPath(graph, 1, n-1)
        yield STPath(graph, n-1, 0)
        yield STPath(Graph(n, ((0,1),(1,2))), 0, n-1)


def reference(p, drop_direct):
    n = p.graph.nvertices
    s, t = p.start, p.end
    if n > 1 and s == t:
        return Graph(0, ())
    kept = set(p.graph.edges) - {(u, v) for u, v in p.graph.edges if u == t or v == s}
    if drop_direct and n > 2:
        kept.discard((s, t))
    return Graph(n+1, tuple(kept | {(t,n),(n,s)}))


def registered_flag():
    probe = STPath(complete_graph(3, True), 1, 2)
    actual = st_path_to_cycle(probe).target
    matches = tuple(flag for flag in (False, True) if actual == reference(probe, flag))
    assert len(matches) == 1
    return matches[0]


def read_graph(graph, packet):
    n, directed, tape = packet.split('|')
    assert (int(n), directed) == (graph.nvertices, str(graph.directed).lower())
    arcs = tuple(sorted(tuple(map(int, e.split(':'))) for e in tape.split(',') if e))
    assert arcs == graph.edges


def read_walk(target, packet):
    graph_packet, k = packet.rsplit('|', 1)
    read_graph(target.graph, graph_packet)
    assert int(k) == target.threshold


def unweighted_tours(graph):
    edges = set(graph.edges)
    return set(bounded_tours(graph.nvertices, 0,
                             lambda u, v: tuple(sorted((u,v))) not in edges))


def route_inventory(p, source):
    a, b, d, u, lp, lc = (build_route(id_, p) for id_ in ROUTES)
    check_witnesses(a, source, unweighted_tours(a.target))
    check_witnesses(b, source, set(bounded_tours(
        b.target.nvertices, b.target.budget, lambda i, j: b.target.weights[i][j])))
    check_witnesses(d, source, set(brute_paths(d.target)))
    undirected_paths = set(canonical_paths(u.target.graph))
    check_witnesses(u, source, undirected_paths)
    assert lp.target.graph == u.target.graph and lp.target.threshold == u.target.graph.nvertices
    check_witnesses(lp, source, undirected_paths)
    assert set(models(lp.target)) == undirected_paths
    cycles = cycle_tours(lc.target)
    check_witnesses(lc, source, cycles)
    assert set(models(lc.target)) == cycles
    return a.target, b.target, d.target.graph, u.target.graph, lp.target, lc.target


def chain_probes():
    checked = 0
    for n in range(2, 6):
        for path in permutations(range(n)):
            edges = tuple(zip(path,path[1:]))
            p = STPath(Graph(n, edges), path[0], path[-1])
            target = reference(p, True)
            assert tuple(brute_cycles(target)) == (canonical_cycle(path+(n,)),)
            for arc in edges:
                missing = Graph(n+1, tuple(e for e in target.edges if e != arc))
                assert not list(brute_cycles(missing))
                checked += 1
    return checked


def replay(executable, work):
    header = """import FixedPathRoutes
import SplitArcTape
open NPFormal

def native (n : Nat) (arcs : List (Fin n × Fin n)) (s t : Fin n) : FixedCyclePaths.Instance :=
  ⟨⟨n,true,SplitArcTape.edgeAdj arcs⟩,s,t⟩

def graph (n : Nat) (directed : Bool) (a : Fin n → Fin n → Bool) : String :=
  let edges := if directed then HamiltonianBounds.arcs a else FiniteGraphCounts.edges a
  let tape := edges.map (fun (u,v) => s!"{u.val}:{v.val}")
  s!"{n}|{directed}|" ++ String.intercalate "," tape

def renderGraph (g : HamiltonianEncoding.Instance) : String := graph g.n g.directed g.adjacent

def renderWalk (g : SpanningLongestPath.Instance) : String :=
  graph g.n false g.adjacent ++ s!"|{g.minimum}"

def weights (g : WeightedTours.Instance) : String :=
  let indices := List.finRange g.n
  let tape := indices.flatMap (fun u => indices.map (fun v => toString (g.weight u v)))
  s!"{g.n}|{g.weightBits}|{g.budget}|{g.budgetBits}|{WeightedTours.pairs g}|{WeightedTours.payload g}|" ++
    String.intercalate "," tape

def primitive (n : Nat) (arcs : List (Fin n × Fin n)) (s t : Fin n) : String :=
  let input := native n arcs s t
  let out := fun drop => FixedPathCycle.target drop input
  graph (out false).n true (out false).adjacent ++ ";" ++ graph (out true).n true (out true).adjacent

def routes (drop : Bool) (n : Nat) (arcs : List (Fin n × Fin n)) (s t : Fin n) : String :=
  let input := native n arcs s t
  String.intercalate ";" [
    renderGraph (FixedPathRoutes.undirectedCycle drop input),
    weights (FixedPathRoutes.tsp drop input),
    renderGraph (FixedPathRoutes.directedPath drop input),
    renderGraph (FixedPathRoutes.undirectedPath drop input),
    renderWalk (FixedPathRoutes.longestPath drop input),
    renderWalk (FixedPathRoutes.longestCycle drop input)]
"""
    registered = {row['id']: row for row in route_registry()['routes'] if CLOSURE in row['steps']}
    assert set(registered) == set(ROUTES)
    assert all(registered[id_]['counting'] == 'bijective' and tuple(registered[id_]['steps']) == steps
               for id_, steps in ROUTES.items())
    drops = registered_flag()
    drop = str(drops).lower()
    fixtures, consumers = [], []
    saved = cycles = false_inputs = 0
    for p in graph_inputs():
        n = p.graph.nvertices
        args = f'{n} {list(p.graph.edges)} {p.start} {p.end}'
        source = {w for w in permutations(range(n)) if p.accepts(w)}
        ordinary, compact = (reference(p, drop_direct) for drop_direct in (False, True))
        target_words = {canonical_cycle(w+(n,)) for w in source}
        assert len(target_words) == len(source)
        assert set(brute_cycles(ordinary)) == set(brute_cycles(compact)) == target_words
        reduction = st_path_to_cycle(p)
        assert reduction.target == (compact if drops else ordinary)
        check_witnesses(reduction, source, target_words)
        saving = n > 2 and p.start != p.end and (p.start,p.end) in p.graph.edges
        difference = set(ordinary.edges) - set(compact.edges)
        assert set(compact.edges) <= set(ordinary.edges)
        assert difference == ({(p.start,p.end)} if saving else set())
        saved += saving
        cycles += len(source)
        false_inputs += not source
        fixtures.append(((ordinary, compact), f'#eval IO.println (primitive {args})'))
        if n <= 2 or n >= 4 or (p.start, p.end) == (0,2):
            consumers.append((route_inventory(p, source), f'#eval IO.println (routes {drop} {args})'))

    for offset in range(0, len(fixtures), 48):
        for expected, line in lean_records(executable, work, 'FixedPathPrimitiveReplay.lean', header,
                                          fixtures[offset:offset+48]):
            for graph, data in zip(expected,line.split(';'),strict=True):
                read_graph(graph, data)
    for offset in range(0, len(consumers), 12):
        for expected, line in lean_records(executable, work, 'FixedPathRoutesReplay.lean', header,
                                          consumers[offset:offset+12]):
            a, b, d, u, lp, lc = expected
            x, y, z, t, p, q = line.split(';')
            read_graph(a,x)
            read_tsp(b,y)
            read_graph(d,z)
            read_graph(u,t)
            read_walk(lp,p)
            read_walk(lc,q)
    assert cycles > 1 and saved > 1 and false_inputs > 1
    return dict(primitive_profiles=len(fixtures), route_source_profiles=len(consumers), route_checks=len(consumers)*6,
                source_witnesses=cycles, false_inputs=false_inputs, smaller_targets=saved,
                rejected_chain_deletions=chain_probes(), registered_drops_direct=drops)


def main():
    memory = limit_memory(1024)
    formal = ROOT / 'formal'
    pin = formal / 'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/', '--').replace(':', '---')
    local = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', local if local.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    paths = HERE.parent / 'hamiltonian_cycle_paths'
    destinations = HERE.parent / 'hamiltonian_cycle_destinations'
    guarded = HERE.parent / 'hamiltonian_guarded_ports'
    deletion = HERE.parent / 'graph_deletion'
    closure = local_proof_closure((*MODULES, 'SplitArcTape'), (HERE, paths, destinations, guarded,
        formal, formal / 'vendor/palomar'))
    tracked = tuple(p for _, p in closure) + (
        Path(__file__), pin, ROOT / 'graphs.py', ROOT / 'tsp.py', ROOT / 'hamiltonian.py',
        ROOT / 'routes.json', ROOT / 'reductions.json', ROOT / 'routing.py', ROOT / 'formulas.py',
        ROOT / 'classic.py', ROOT / 'encodings/size_maps.py', ROOT / 'transforms/paths.py',
        ROOT / 'transforms/walks.py', ROOT / 'families/walks.py', ROOT / 'families/models.py',
        ROOT / 'rubin.py', ROOT / 'optimality/memory.py', paths / 'verify.py',
        paths / 'undirected_replay.py', guarded / 'verify.py', destinations / 'verify.py',
        deletion / 'lean_replay.py', deletion / 'verify_fan.py',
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
    with TemporaryDirectory(prefix='fixed-path-cycle-audit-', dir=scratch) as temporary:
        work = Path(temporary)
        compile_proof_closure(executable, work, closure)
        audit = work / 'FixedPathCycleAudit.lean'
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
    report = dict(successful=True, toolchain=version, sha256=before, audited_declarations=axioms,
                  routes=list(ROUTES), route_steps=ROUTES, replay=checked,
                  memory=memory, peak_job_commit_bytes=peak_memory())
    receipt = ROOT / 'results/fixed-hamiltonian-path-cycle-lean.json'
    receipt.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8', newline='\n')
    print(f'{len(axioms)} declarations checked. Replay {checked}. Peak {report["peak_job_commit_bytes"]} bytes.')


if __name__ == '__main__':
    main()
