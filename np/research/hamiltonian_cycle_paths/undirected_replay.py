"""Exhaustive small witness checks and cross-language graph replay."""

from np.families.walks import models
from np.graphs import Graph, brute_cycles
from np.research.hamiltonian_guarded_ports.verify import lean_records
from np.routing import build_route
from np.transforms.paths import directed_cycle_to_undirected_path


ROUTE_IDS = tuple('C10-undirected-hamiltonian-cycle-' + problem
                  for problem in ('undirected-hamiltonian-path', 'longest-path'))


def canonical_paths(graph):
    """Enumerate all paths independently of the reduction and Rubin solver."""
    neighbors = [set() for _ in range(graph.nvertices)]
    for u, v in graph.edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    for first in range(graph.nvertices):
        stack = [(first,)]
        while stack:
            word = stack.pop()
            if len(word) == graph.nvertices:
                if word[0] < word[-1]:
                    yield word
                continue
            stack.extend(word + (v,) for v in neighbors[word[-1]] if v not in word)


def check_witnesses(reduction, source, paths):
    assert reduction.counting == 'bijective'
    assert reduction.target.size == reduction.predicted_size
    assert {reduction.encode(w) for w in source} == paths
    assert {reduction.decode(w) for w in paths} == source
    assert all(reduction.target.accepts(w) for w in paths)
    assert all(reduction.encode(reduction.decode(w)) == w for w in paths)
    assert all(reduction.decode(reduction.encode(w)) == w for w in source)


def replay(executable, work, primitive_inputs, h07_inputs):
    header = """import H07UndirectedPaths
import SplitArcTape
open NPFormal

def render (g : HamiltonianEncoding.Instance) (threshold : Nat) : String :=
  let edges := FiniteGraphCounts.edges g.adjacent
  s!"{g.n}|{g.directed}|{threshold}|" ++
    String.intercalate "," (edges.map (fun (u,v) => s!"{u.val}:{v.val}"))

def primitive (n : Nat) (edges : List (Fin n × Fin n)) : String :=
  let graph := DirectedUndirectedPaths.target ⟨n,SplitArcTape.edgeAdj edges⟩
  render graph graph.n

def route (n : Nat) (edges : List (Fin n × Fin n)) : String :=
  let cycle := H07DirectedPaths.cycle edges
  let labels := List.finRange cycle.n
  let lookup := (labels.map fun u => (labels.map (cycle.adjacent u)).toArray).toArray
  let cached : DirectedSplit.Instance := ⟨cycle.n, fun u v => lookup[u.val]![v.val]!⟩
  render (DirectedUndirectedPaths.target cached) (H07UndirectedPaths.longestTarget edges).minimum
"""
    fixtures = []
    primitive_tours = false_inputs = route_tours = 0
    for g in primitive_inputs:
        reduction = directed_cycle_to_undirected_path(g)
        graph = reduction.target.graph
        n = g.nvertices
        assert (graph.nvertices, len(graph.edges)) == (
            (2, 0) if n < 2 else (3*n+1, 2*n+len(g.edges)))
        source = set(brute_cycles(g))
        paths = set(canonical_paths(graph))
        check_witnesses(reduction, source, paths)
        if n >= 2:
            assert all(w[0] == 1 and w[-2:] == (0, 3*n) for w in paths)
        primitive_tours += len(source)
        false_inputs += not source
        fixtures.append(((graph, graph.nvertices), f'#eval IO.println (primitive {n} {list(g.edges)})'))

    for g in h07_inputs:
        path, longest = (build_route(id_, g) for id_ in ROUTE_IDS)
        graph = path.target.graph
        assert longest.target.graph == graph
        assert longest.target.minimum == longest.target.threshold == graph.nvertices
        source = set(brute_cycles(g))
        paths = {path.encode(w) for w in source}
        if graph.nvertices <= 16:
            paths = set(canonical_paths(graph))
            assert set(models(longest.target)) == paths
        check_witnesses(path, source, paths)
        check_witnesses(longest, source, paths)
        assert all(path.encode(w) == longest.encode(w) for w in source)
        route_tours += len(source)
        fixtures.append(((graph, longest.target.threshold),
                         f'#eval IO.println (route {g.nvertices} {list(g.edges)})'))

    edges = 0
    batch_size = 12
    batches = (fixtures[offset:offset+batch_size] for offset in range(0, len(fixtures), batch_size))
    records = (record for batch in batches
               for record in lean_records(executable, work, 'UndirectedCyclePathsReplay.lean', header, batch))
    for expected, line in records:
        graph, threshold = expected
        n, directed, k, tape = line.split('|')
        assert (int(n), directed, int(k)) == (graph.nvertices, 'false', threshold)
        actual = tuple(tuple(map(int, edge.split(':'))) for edge in tape.split(',') if edge)
        assert tuple(sorted(actual)) == graph.edges
        edges += len(actual)

    # Omitting the remaining leaf makes this known no-instance a false positive.
    example = Graph(3, ((0, 1), (1, 0), (2, 0)))
    assert not list(brute_cycles(example))
    result = directed_cycle_to_undirected_path(example).target.graph
    leafless = Graph(9, tuple(e for e in result.edges if 9 not in e), False)
    assert (1, 2, 3, 4, 5, 0, 8, 7, 6) in set(canonical_paths(leafless))
    assert not list(canonical_paths(result))
    return dict(lean_primitive_graphs=len(primitive_inputs), lean_h07_graphs=len(h07_inputs),
                lean_output_edges=edges, python_primitive_cycles=primitive_tours,
                python_primitive_false=false_inputs, h07_route_cycles=route_tours,
                leafless_counterexamples=1)
