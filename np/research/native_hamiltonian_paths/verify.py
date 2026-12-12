"""Replay the registered endpoint-sensitive and reference path compositions."""

from dataclasses import replace
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.families.walks import models
from np.graphs import Graph, brute_cycles
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.fixed_path_cycle.verify import read_graph, read_walk, unweighted_tours
from np.research.graph_deletion.lean_replay import AXIOMS, DECLARATIONS, FORBIDDEN
from np.research.graph_deletion.verify_fan import compile_proof_closure, local_proof_closure
from np.research.hamiltonian_cycle_destinations.verify import bounded_tours, read_tsp
from np.research.hamiltonian_cycle_paths.undirected_replay import canonical_paths, check_witnesses
from np.research.hamiltonian_cycle_paths.verify import complete_graph, small_graphs
from np.research.hamiltonian_guarded_ports.verify import lean_records
from np.routing import build_path, build_route, route_registry
from np.rubin import HamiltonianPath, brute_paths, path_to_cycle


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = ('RegisteredLongestPath', 'NativePathPrefix', 'NativePathRoutes',
           'NativePathRouteSizes', 'SplitArcCardinality', 'NativePathEndpointFrontier')
DHP = 'directed-hamiltonian-path'
UHP = 'undirected-hamiltonian-path'
DHC = 'directed-hamiltonian-cycle'
LP = 'longest-path'
LC = 'longest-cycle'
ST = 'st-directed-hamiltonian-path'
EXPECTED = (
    (DHC, LP, ('K25-dhc-uhp', 'LW01-longest-path')),
    (DHP, UHP, ('RB01-dhp', 'K25-dhc-uhp')),
    (DHP, ST, ('RB01-dhp', 'K25-dhc-st')),
    (DHP, LP, ('RB01-dhp', 'K25-dhc-uhp', 'LW01-longest-path')),
    (UHP, 'tsp', ('RB01-uhp', 'H05Z')),
    (UHP, LC, ('RB01-uhp', 'LW01-longest-cycle')),
)

HEADER = """import NativePathRouteSizes
open NPFormal
open NativePathRoutes

def ug (n : Nat) (es : List (Fin n × Fin n)) : NativePathPrefix.Input :=
  let a := SplitArcTape.edgeAdj es
  ⟨⟨n,false,fun u v => a u v || a v u⟩,fun _ u v => Bool.or_comm (a u v) (a v u)⟩

def dg (n : Nat) (es : List (Fin n × Fin n)) : NativePathPrefix.Input :=
  ⟨⟨n,true,SplitArcTape.edgeAdj es⟩,fun impossible => Bool.noConfusion impossible⟩

def packet (n : Nat) (directed : Bool) (a : Fin n → Fin n → Bool) : String :=
  let edges := if directed then HamiltonianBounds.arcs a else FiniteGraphCounts.edges a
  let tape := edges.map (fun (u,v) => s!"{u.val}:{v.val}")
  s!"{n}|{directed}|" ++ String.intercalate "," tape

def graph (g : HamiltonianEncoding.Instance) : String := packet g.n g.directed g.adjacent

def walk (g : SpanningLongestPath.Instance) : String := packet g.n false g.adjacent ++ s!"|{g.minimum}"

def fixed (p : FixedCyclePaths.Instance) : String := graph p.graph ++ s!"|{p.start.val}|{p.finish.val}"

def weights (g : WeightedTours.Instance) : String :=
  let indices := List.finRange g.n
  let tape := indices.flatMap (fun u => indices.map (fun v => toString (g.weight u v)))
  s!"{g.n}|{g.weightBits}|{g.budget}|{g.budgetBits}|{WeightedTours.pairs g}|{WeightedTours.payload g}|" ++
    String.intercalate "," tape

def showDhp (compact : Bool) (n : Nat) (es : List (Fin n × Fin n)) : String :=
  let input := dg n es
  String.intercalate ";" [graph (NativePathPrefix.cycle compact input), graph (undirectedPath compact input),
    fixed (fixedPath compact input), walk (longestPath compact input)]

def showUhp (compact : Bool) (n : Nat) (es : List (Fin n × Fin n)) : String :=
  let input := ug n es
  String.intercalate ";" [graph (NativePathPrefix.cycle compact input),weights (tsp compact input rfl),
    walk (longestCycle compact input),walk (RegisteredLongestPath.target input.graph)]

def showDhc (n : Nat) (es : List (Fin n × Fin n)) : String :=
  walk (directedLongest ⟨n,SplitArcTape.edgeAdj es⟩)
"""


def vetted_routes():
    registry = route_registry()['routes']
    routes = {}
    for source, target, steps in EXPECTED:
        hits = [r for r in registry if (r['source'], r['target'], tuple(r['steps'])) == (source, target, steps)
                and r['counting'] == 'bijective']
        assert len(hits) == 1, (source, target, steps)
        routes[source, target] = hits[0]
    return routes


def lean_args(graph):
    edges = ','.join(f'({u},{v})' for u, v in graph.edges)
    return f'{graph.nvertices} [{edges}]'


def fixtures(directed):
    yield from small_graphs(directed, 3 if directed else 4)
    n = 4 if directed else 5
    yield Graph(n, tuple((v, v+1) for v in range(n-1)), directed)
    yield complete_graph(n, directed)
    if directed:
        yield Graph(n, ((3, 0), (0, 1), (1, 2), (3, 1), (0, 2)))


def directed_inventory(path, r, source):
    up, fixed, longest = r
    target = up.target.graph
    undirected_paths = set(canonical_paths(target))
    fixed_paths = {w for w in brute_paths(fixed.target) if fixed.target.accepts(w)}
    check_witnesses(up, source, undirected_paths)
    check_witnesses(fixed, source, fixed_paths)
    check_witnesses(longest, source, undirected_paths)
    assert longest.target.graph == target and longest.target.threshold == target.nvertices
    assert set(models(longest.target)) == undirected_paths
    n, m = path.nvertices, len(path.edges)
    assert (target.nvertices, len(target.edges)) == (3*n+1, 2*n+m)
    assert (fixed.target.graph.nvertices, len(fixed.target.graph.edges), fixed.target.start, fixed.target.end) == (
        n+1, m, 0, n)
    return path, target, fixed.target, longest.target


def undirected_inventory(path, r, standalone, source):
    tour, cycle = r
    tours = unweighted_tours(path)
    check_witnesses(tour, source, set(bounded_tours(
        tour.target.nvertices, tour.target.budget, lambda u, v: tour.target.weights[u][v])))
    check_witnesses(cycle, source, tours)
    assert cycle.target.graph == path and cycle.target.threshold == path.nvertices
    assert set(models(cycle.target)) == tours
    graph = standalone.target.graph
    spanning = set(brute_paths(HamiltonianPath(graph)))
    check_witnesses(standalone, source, spanning)
    assert set(models(standalone.target)) == spanning
    assert standalone.target.threshold == graph.nvertices
    return path, tour.target, cycle.target, standalone.target


def supported_attachment_gap(graph, witnesses, registered):
    n = graph.nvertices
    if n < (1 if graph.directed else 2):
        return None
    starts = {w[0]+1 for w in witnesses}
    ends = {w[-1]+1 for w in witnesses}
    arcs = {(u+1,v+1) for u, v in graph.edges}
    if graph.directed:
        arcs.update((0,v) for v in starts)
        arcs.update((v,0) for v in ends)
    else:
        arcs.update((0,v) for v in starts | ends)
    support = Graph(n+1, tuple(arcs), graph.directed)
    assert set(support.edges) <= set(registered.edges)
    assert set(brute_cycles(support)) == {(0, *(v+1 for v in w)) for w in witnesses}
    return len(registered.edges) - len(support.edges)


def path_profiles(routes):
    for directed in (True, False):
        name = DHP if directed else UHP
        primitive = 'RB01-dhp' if directed else 'RB01-uhp'
        consumers = (UHP, ST, LP) if directed else ('tsp', LC)
        for graph in fixtures(directed):
            p = HamiltonianPath(graph)
            source = set(brute_paths(p))
            baseline = path_to_cycle(p)
            compact = build_reduction(primitive, p)
            assert compact.metadata['endpoint_sensitive']
            standalone = None if directed else build_reduction('LW01-longest-path', p)
            assert baseline.target.nvertices == compact.target.nvertices
            assert set(compact.target.edges) <= set(baseline.target.edges)
            for registered, prefix in ((False, baseline), (True, compact)):
                results = []
                for target in consumers:
                    row = routes[name, target]
                    if registered:
                        reduction = build_route(row['id'], p)
                    else:
                        suffix = build_path(prefix.target_id, row['steps'][1:], prefix.target)
                        reduction = replace(suffix, source_id=prefix.source_id, source=prefix.source,
                                            encode=lambda w, first=prefix, last=suffix: last.encode(first.encode(w)),
                                            decode=lambda w, first=prefix, last=suffix: first.decode(last.decode(w)))
                    results.append(reduction)
                check_witnesses(prefix, source, set(brute_cycles(prefix.target)))
                values = (directed_inventory(prefix.target, results, source) if directed else
                          undirected_inventory(prefix.target, results, standalone, source))
                command = f'#eval IO.println ({"showDhp" if directed else "showUhp"} {str(registered).lower()} {lean_args(graph)})'
                saving = len(prefix.target.edges) < len(baseline.target.edges)
                support_gap = supported_attachment_gap(graph, source, prefix.target) if registered else None
                yield directed, registered, values, command, len(source), saving, support_gap


def stage_packet(directed, values, record):
    if directed:
        prefix, undirected, fixed, longest = values
        a, b, c, d = record.split(';')
        read_graph(prefix, a)
        read_graph(undirected, b)
        p, s, t = c.rsplit('|', 2)
        read_graph(fixed.graph, p)
        assert (int(s), int(t)) == (fixed.start, fixed.end)
        read_walk(longest, d)
    else:
        prefix, tour, cycle, longest = values
        a, b, c, d = record.split(';')
        read_graph(prefix, a)
        read_tsp(tour, b)
        read_walk(cycle, c)
        read_walk(longest, d)


def replay(executable, work):
    routes = vetted_routes()
    cases = []
    sizes = dict(directed_path_profiles=0, undirected_path_profiles=0, directed_cycle_profiles=0,
                 registered_route_checks=0, universal_route_checks=0,
                 registered_attachment='endpoint_sensitive',
                 smaller_profiles=0, smaller_positive_profiles=0, registered_witness_pairs=0,
                 support_profiles=0, smaller_support_positive_profiles=0)
    for directed, registered, values, command, count, saving, support_gap in path_profiles(routes):
        cases.append(((directed, values), command))
        sizes['directed_path_profiles' if directed else 'undirected_path_profiles'] += 1
        sizes['smaller_profiles'] += bool(saving)
        sizes['smaller_positive_profiles'] += bool(saving and count)
        sizes['support_profiles'] += support_gap is not None
        sizes['smaller_support_positive_profiles'] += bool(support_gap and count)
        if registered:
            sizes['registered_route_checks'] += 3 if directed else 2
            sizes['registered_witness_pairs'] += count * (3 if directed else 2)
        else:
            sizes['universal_route_checks'] += 3 if directed else 2
    for offset in range(0, len(cases), 32):
        for (directed, expected), line in lean_records(executable, work, 'NativePathReplay.lean', HEADER,
                                                       cases[offset:offset+32]):
            stage_packet(directed, expected, line)

    cases = []
    for graph in fixtures(True):
        source = set(brute_cycles(graph))
        reduction = build_route(routes[DHC, LP]['id'], graph)
        target = reduction.target.graph
        witnesses = set(canonical_paths(target))
        check_witnesses(reduction, source, witnesses)
        assert set(models(reduction.target)) == witnesses
        assert reduction.target.threshold == target.nvertices
        expected = (3*graph.nvertices+1, 2*graph.nvertices+len(graph.edges)) if graph.nvertices >= 2 else (2, 0)
        assert (target.nvertices, len(target.edges)) == expected
        sizes['registered_route_checks'] += 1
        sizes['registered_witness_pairs'] += len(source)
        cases.append((reduction.target, f'#eval IO.println (showDhc {lean_args(graph)})'))
    for offset in range(0, len(cases), 36):
        for expected, line in lean_records(executable, work, 'NativeCycleLongestReplay.lean', HEADER,
                                          cases[offset:offset+36]):
            read_walk(expected, line)
    sizes['directed_cycle_profiles'] = len(cases)
    assert sizes['smaller_positive_profiles'] > 0 and sizes['smaller_support_positive_profiles'] > 0
    return sizes, {r['id']: r['steps'] for r in routes.values()}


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
    fixed = HERE.parent / 'fixed_path_cycle'
    deletion = HERE.parent / 'graph_deletion'
    closure = local_proof_closure(MODULES, (HERE, paths, destinations, guarded, formal, formal / 'vendor/palomar'))
    tracked = tuple(p for _, p in closure) + (
        Path(__file__), pin, ROOT / 'graphs.py', ROOT / 'tsp.py', ROOT / 'hamiltonian.py',
        ROOT / 'routes.json', ROOT / 'reductions.json', ROOT / 'routing.py', ROOT / 'registry.py',
        ROOT / 'formulas.py', ROOT / 'reductions.py', ROOT / 'classic.py', ROOT / 'encodings/size_maps.py',
        ROOT / 'transforms/paths.py', ROOT / 'transforms/walks.py', ROOT / 'families/walks.py',
        ROOT / 'rubin.py', ROOT / 'optimality/memory.py', paths / 'verify.py',
        paths / 'undirected_replay.py', guarded / 'verify.py', destinations / 'verify.py',
        fixed / 'verify.py', deletion / 'lean_replay.py', deletion / 'verify_fan.py',
    )

    def hashes():
        return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in tracked}

    before = hashes()
    names = []
    for module in MODULES:
        source = (HERE / f'{module}.lean').read_text(encoding='utf-8')
        assert not FORBIDDEN.search(source), module
        names.extend(f'NPFormal.{module}.{decl}' for decl in DECLARATIONS.findall(source))
    scratch = ROOT / 'tmp'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='native-path-proof-replay-', dir=scratch) as temporary:
        work = Path(temporary)
        compile_proof_closure(executable, work, closure)
        audit = work / 'NativePathAudit.lean'
        audit.write_text(''.join(f'import {module}\n' for module in MODULES)
                         + ''.join(f'#print axioms {name}\n' for name in names), encoding='utf-8')
        result = subprocess.run([str(executable), '-j', '1', '-s', '8192', audit.name], cwd=work,
                                env=dict(os.environ, LEAN_PATH=str(work)), capture_output=True,
                                text=True, encoding='utf-8', timeout=120, check=True)
        pairs = AXIOMS.findall(result.stdout)
        axioms = {name: sorted(a.strip() for a in raw.split(',') if a.strip()) for name, raw in pairs}
        assert len(names) == len(pairs) == len(axioms) and set(axioms) == set(names)
        assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())
        checked, routes = replay(executable, work)
    assert before == hashes()
    report = dict(successful=True, toolchain=version, sha256=before, audited_declarations=axioms,
                  routes=list(routes), route_steps=routes, replay=checked,
                  memory=memory, peak_job_commit_bytes=peak_memory())
    receipt = ROOT / 'results/native-hamiltonian-paths-lean.json'
    receipt.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8', newline='\n')
    print(f'{len(axioms)} declarations checked. Replay {checked}. Peak {report["peak_job_commit_bytes"]} bytes.')


if __name__ == '__main__':
    main()
