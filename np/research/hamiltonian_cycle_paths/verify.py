"""Verify the path suffixes and the four registered H07 compositions."""

from hashlib import sha256
from itertools import combinations, permutations, product
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from np.graphs import Graph, brute_cycles
from np.optimality.memory import limit_memory, peak_memory
from np.research.graph_deletion.lean_replay import AXIOMS, DECLARATIONS, FORBIDDEN
from np.research.graph_deletion.verify_fan import compile_proof_closure, local_proof_closure
from np.research.hamiltonian_cycle_paths import undirected_replay
from np.research.hamiltonian_guarded_ports.verify import lean_records
from np.routing import build_route
from np.rubin import brute_paths
from np.transforms.paths import cycle_to_directed_path, cycle_to_st_path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = ('LastPermutation', 'DirectedCyclePaths', 'FixedCyclePaths', 'SplitArcTape',
           'H07DirectedPaths', 'CycleSplitMask')
UNDIRECTED_MODULES = ('UndirectedPathEndpoints', 'SeamRotation', 'OneLeafCyclePath',
                      'DirectedUndirectedPaths', 'SpanningLongestPath', 'H07UndirectedPaths',
                      'UniformLeafMinimum', 'OneLeafEdgeCounts', 'SpanningThresholdMinimum')
ROUTE_IDS = tuple('C10-undirected-hamiltonian-cycle-' + variant
                  for variant in ('directed-hamiltonian-path', 'st-directed-hamiltonian-path'))


def small_graphs(directed, max_order):
    for n in range(max_order + 1):
        labels = range(n)
        edges = (tuple((u, v) for u, v in product(labels, repeat=2) if u != v)
                 if directed else tuple(combinations(labels, 2)))
        for mask in range(1 << len(edges)):
            yield Graph(n, tuple(e for i, e in enumerate(edges) if mask & (1 << i)), directed)


def complete_graph(n, directed):
    labels = range(n)
    if directed:
        return Graph(n, tuple((u, v) for u, v in product(labels, repeat=2) if u != v))
    return Graph(n, tuple(combinations(labels, 2)), False)


def h07_inputs():
    yield from small_graphs(False, 3)
    for n in (4, 5):
        yield complete_graph(n, False)
    yield Graph(5, ((0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3)), False)
    yield Graph(6, tuple(e for e in combinations(range(6), 2) if e != (1, 2)), False)
    yield Graph(9, tuple(e for block in (range(5), range(4, 9)) for e in combinations(block, 2)), False)


def replay_primitive_counts():
    profiles = tours = false_profiles = 0
    for g in small_graphs(True, 4):
        plain, fixed = cycle_to_directed_path(g), cycle_to_st_path(g)
        assert plain.target.graph == fixed.target.graph
        n = g.nvertices
        out = plain.target.graph
        assert (out.nvertices, len(out.edges)) == ((2, 0) if n < 2 else (n+1, len(g.edges)))
        assert out.directed and (fixed.target.start, fixed.target.end) == (0, out.nvertices-1)
        source = set(brute_cycles(g))
        target = set(brute_paths(plain.target))
        assert target == {w + (n,) for w in source}
        fixed_target = {w for w in permutations(range(out.nvertices)) if fixed.target.accepts(w)}
        assert fixed_target == target
        for r in (plain, fixed):
            assert r.counting == 'bijective'
            assert r.target.size == r.predicted_size
            assert {r.encode(w) for w in source} == target
            assert {r.decode(w) for w in target} == source
            assert all(r.encode(r.decode(w)) == w for w in target)
            assert all(r.decode(r.encode(w)) == w for w in source)
        profiles += 1
        tours += len(source)
        false_profiles += not source
    assert profiles == 4166 and tours == 1553
    return dict(python_primitive_graphs=profiles, python_primitive_cycles=tours,
                python_primitive_false=false_profiles)


def replay_graphs(executable, work):
    header = """import H07DirectedPaths
import SplitArcTape
open NPFormal

def render (g : HamiltonianEncoding.Instance) (s t : Fin g.n) : String :=
  let arcs := HamiltonianBounds.arcs g.adjacent
  s!"{g.n}|{g.directed}|{s.val}|{t.val}|" ++
    String.intercalate "," (arcs.map (fun (u,v) => s!"{u.val}:{v.val}"))

def primitive (n : Nat) (edges : List (Fin n × Fin n)) : String :=
  let g := FixedCyclePaths.target ⟨n,SplitArcTape.edgeAdj edges⟩
  render g.graph g.start g.finish

def route (n : Nat) (edges : List (Fin n × Fin n)) : String :=
  let g := H07DirectedPaths.fixedTarget edges
  render g.graph g.start g.finish
"""
    fixtures = []
    primitive_cases = tuple(small_graphs(True, 3)) + (complete_graph(4, True), Graph(4, ()),
                        Graph(4, ((0, 1), (1, 2), (2, 3), (3, 0))), complete_graph(5, True))
    for g in primitive_cases:
        reduction = cycle_to_st_path(g)
        fixtures.append((reduction.target, f'#eval IO.println (primitive {g.nvertices} {list(g.edges)})'))

    route_tours = 0
    route_graphs = 0
    for g in h07_inputs():
        plain, fixed = (build_route(route, g) for route in ROUTE_IDS)
        assert plain.target.graph == fixed.target.graph
        source = tuple(brute_cycles(g))
        p = tuple(plain.encode(w) for w in source)
        q = tuple(fixed.encode(w) for w in source)
        assert p == q and len(set(p)) == len(source)
        assert plain.counting == fixed.counting == 'bijective'
        assert all(plain.target.accepts(w) and fixed.target.accepts(w) for w in p)
        assert tuple(plain.decode(w) for w in p) == source
        assert tuple(fixed.decode(w) for w in q) == source
        fixtures.append((fixed.target, f'#eval IO.println (route {g.nvertices} {list(g.edges)})'))
        route_graphs += 1
        route_tours += len(source)

    arcs = 0
    for expected, line in lean_records(executable, work, 'CyclePathGraphReplay.lean', header, fixtures):
        n, directed, start, end, tape = line.split('|')
        target = expected.graph
        assert (int(n), directed, int(start), int(end)) == (
            target.nvertices, 'true', expected.start, expected.end)
        actual = tuple(tuple(map(int, arc.split(':'))) for arc in tape.split(',') if arc)
        assert tuple(sorted(actual)) == target.edges
        arcs += len(actual)
    return dict(lean_primitive_graphs=len(primitive_cases), lean_h07_graphs=route_graphs,
                lean_output_arcs=arcs, h07_route_cycles=route_tours)


def replay_words(executable, work):
    header = """import LastPermutation
import SelectorWalk
open NPFormal PermutationMatrix

def labels {n : Nat} (p : Permutation n) : String :=
  toString ((List.finRange n).map (fun i => (p.val i).val))

def word (n : Nat) (xs : List (Fin n)) (size : xs.length = n)
    (unique : xs.Nodup) (full : ∀ i, i ∈ xs) : String :=
  let p := SelectorWalk.permutationOfWord xs size unique full
  let codec := LastPermutation.witnesses n
  let out := codec.encode p
  labels out.val ++ "|" ++ labels (codec.decode out)
"""
    fixtures = []
    for n in range(2, 7):
        for tour in brute_cycles(complete_graph(n, True)):
            line = f'#eval IO.println (word {n} {list(tour)} (by decide) (by decide) (by decide))'
            fixtures.append(((tour + (n,), tour), line))
    for expected, line in lean_records(executable, work, 'CyclePathWordReplay.lean', header, fixtures):
        assert tuple(tuple(json.loads(word)) for word in line.split('|')) == expected
    return dict(lean_word_round_trips=len(fixtures))


def main():
    memory = limit_memory(1024)
    formal = ROOT / 'formal'
    pin = formal / 'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/', '--').replace(':', '---')
    local = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', local if local.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    research = HERE.parent
    closure = local_proof_closure((*MODULES, *UNDIRECTED_MODULES, 'SelectorWalk'), (
        HERE, research / 'hamiltonian_guarded_ports', research / 'hamiltonian_edge_support',
        formal, formal / 'vendor/palomar'))
    tracked = tuple(source for _, source in closure) + (
        Path(__file__), pin, ROOT / 'graphs.py', ROOT / 'hamiltonian.py', ROOT / 'rubin.py',
        ROOT / 'routes.json', ROOT / 'routing.py', ROOT / 'formulas.py', ROOT / 'reductions.json',
        ROOT / 'transforms/paths.py', ROOT / 'families/models.py', ROOT / 'optimality/memory.py',
        ROOT / 'transforms/walks.py', ROOT / 'families/walks.py', ROOT / 'encodings/size_maps.py',
        Path(undirected_replay.__file__),
        research / 'graph_deletion/lean_replay.py', research / 'graph_deletion/verify_fan.py',
        research / 'hamiltonian_guarded_ports/verify.py',
    )

    def hashes():
        return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in tracked}

    snapshot = hashes()
    declarations = []
    for name in (*MODULES, *UNDIRECTED_MODULES):
        source = (HERE / f'{name}.lean').read_text(encoding='utf-8')
        assert not FORBIDDEN.search(source), name
        source = re.sub(r"(?m)^(?:(?:@\[[^\]\n]+\]|noncomputable)[ \t]+)+", "", source)
        declarations.extend(f'NPFormal.{name}.{field}' for field in DECLARATIONS.findall(source))
    scratch = ROOT / 'tmp'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='cycle-paths-audit-', dir=scratch) as temporary:
        work = Path(temporary)
        compile_proof_closure(executable, work, closure)
        audit = work / 'CyclePathsAudit.lean'
        audit.write_text(''.join(f'import {name}\n' for name in (*MODULES, *UNDIRECTED_MODULES))
                         + ''.join(f'#print axioms {name}\n' for name in declarations), encoding='utf-8')
        checked = subprocess.run([str(executable), '-j', '1', '-s', '8192', audit.name], cwd=work,
                                 env=dict(os.environ, LEAN_PATH=str(work)), capture_output=True,
                                 text=True, encoding='utf-8', timeout=120)
        if checked.returncode:
            raise RuntimeError(checked.stdout + checked.stderr)
        pairs = AXIOMS.findall(checked.stdout)
        axioms = {name: sorted(a.strip() for a in raw.split(',') if a.strip()) for name, raw in pairs}
        assert len(declarations) == len(pairs) == len(axioms) and set(axioms) == set(declarations)
        assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())
        replay = replay_graphs(executable, work) | replay_words(executable, work)
        undirected = undirected_replay.replay(
            executable, work, tuple(small_graphs(True, 3)) + (
                complete_graph(4, True), Graph(4, ()),
                Graph(4, ((0, 1), (1, 2), (2, 3), (3, 0))), complete_graph(5, True)),
            tuple(h07_inputs()),
        )
    replay |= replay_primitive_counts()
    assert snapshot == hashes()
    common = dict(successful=True, toolchain=version, sha256=snapshot,
                  memory=memory, peak_job_commit_bytes=peak_memory())
    for family, modules, routes, profile in (
        ('directed', MODULES, ROUTE_IDS, replay),
        ('undirected', UNDIRECTED_MODULES, undirected_replay.ROUTE_IDS, undirected),
    ):
        confirmed = {name: assumptions for name, assumptions in axioms.items() if name.split('.')[1] in modules}
        report = dict(common, audited_declarations=confirmed, replay=profile, routes=routes)
        receipt = ROOT / f'results/hamiltonian-{family}-paths-lean.json'
        receipt.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8', newline='\n')
        print(f'{family}: {len(confirmed)} declarations checked. Replay {profile}.')
    print(f'Peak commit {common["peak_job_commit_bytes"]} bytes.')


if __name__ == '__main__':
    main()
