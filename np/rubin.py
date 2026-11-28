"""Audited adaptations from Rubin 1974, sections 3, 6 and 7.

Mixed-arc rules are not imported blindly: this package separates pure directed
and undirected graphs, and allows a directed two-cycle. See RUBIN_AUDIT.md.
"""

from dataclasses import dataclass
from itertools import permutations

from .graphs import Graph,GraphSize
from .reductions import Reduction


@dataclass(frozen=True)
class HamiltonianPath:
    graph: Graph

    @property
    def size(self):
        return self.graph.size

    @property
    def parameters(self):
        params = self.graph.parameters.copy()
        del params["cycle_rotation"],params["cycle_reversal"]
        return params | {"endpoints":"free","path_reversal":"retained" if self.graph.directed else "quotiented",
                         "empty_path":"one_witness"}

    def accepts(self,path):
        n = self.graph.nvertices
        if len(path) != n or any(type(v) is not int for v in path) or set(path) != set(range(n)):
            return False
        if not self.graph.directed and n > 1 and path[0] > path[-1]:
            return False
        adjacency = self.graph.adjacency
        return all(v in adjacency[u] for u,v in zip(path,path[1:]))


def paths(problem):
    """Native adjacency DFS; includes one empty path and quotients U reversal."""
    graph = problem.graph
    n,adjacency = graph.nvertices,graph.adjacency
    if n == 0:
        yield ()
        return
    if n>2:
        if graph.directed:
            incoming=[0]*n
            for a,b in graph.edges:incoming[b]+=1
            starts=[v for v in range(n) if not incoming[v]];ends=[v for v in range(n) if not adjacency[v]]
            if len(starts)>1 or len(ends)>1:return
            if len(starts)==len(ends)==1:
                s,t=starts[0],ends[0]
                if s==t:return
                from .graphs import cycles
                support=Graph(n,graph.edges+((t,s),))
                for cycle in cycles(support):
                    j=cycle.index(s);yield cycle[j:]+cycle[:j]
                return
        else:
            if any(not row for row in adjacency):return
            leaves=[v for v in range(n) if len(adjacency[v])==1]
            if len(leaves)>2:return
            if len(leaves)==2:
                s,t=leaves
                if t in adjacency[s]:return  # Isolated two-vertex component.
                from .graphs import cycles
                support=Graph(n,graph.edges+((s,t),),False)
                for cycle in cycles(support):
                    j=cycle.index(s);path=cycle[j:]+cycle[:j]
                    if path[1]==t:path=(s,)+tuple(reversed(path[1:]))
                    yield path
                return
    stack = [((v,),1 << v) for v in reversed(range(n))]
    while stack:
        path,visited = stack.pop()
        if len(path) == n:
            if graph.directed or n == 1 or path[0] < path[-1]:
                yield path
            continue
        for vertex in reversed(adjacency[path[-1]]):
            if not visited & (1 << vertex):
                stack.append((path+(vertex,),visited | (1 << vertex)))


def brute_paths(problem,*,max_vertices=9):
    graph = problem.graph
    if graph.nvertices > max_vertices:
        raise ValueError("permutation oracle vertex cap exceeded")
    edge_set = set(graph.edges)
    for path in permutations(range(graph.nvertices)):
        if not graph.directed and len(path)>1 and path[0]>path[-1]:
            continue
        if all(((u,v) if graph.directed else (min(u,v),max(u,v))) in edge_set
               for u,v in zip(path,path[1:])):
            yield path


def path_to_cycle(problem):
    """Rubin section 3: universal vertex; explicit tiny-instance conventions."""
    graph = problem.graph
    n,e,directed = graph.nvertices,len(graph.edges),graph.directed
    source_id = "directed-hamiltonian-path" if directed else "undirected-hamiltonian-path"
    target_id = "directed-hamiltonian-cycle" if directed else "undirected-hamiltonian-cycle"
    constant = n == 0 if directed else n < 2
    if constant:
        target = Graph(2,((0,1),(1,0))) if directed else Graph(3,((0,1),(1,2),(2,0)),False)
    else:
        edges = [(u+1,v+1) for u,v in graph.edges]+[(0,v+1) for v in range(n)]
        if directed:
            edges.extend((v+1,0) for v in range(n))
        target = Graph(n+1,tuple(edges),directed)
    predicted = (GraphSize(2,2) if directed else GraphSize(3,3)) if constant else GraphSize(n+1,e+(2*n if directed else n))
    def encode(path):
        if not problem.accepts(path):
            raise ValueError("invalid canonical source path")
        return tuple(range(target.nvertices)) if constant else (0,)+tuple(v+1 for v in path)
    def decode(cycle):
        if not target.accepts(cycle):
            raise ValueError("invalid target cycle")
        result = tuple(range(n)) if constant else tuple(v-1 for v in cycle[1:])
        if not problem.accepts(result):
            raise AssertionError("universal-vertex inverse invariant failed")
        return result
    return Reduction("RB01",source_id,target_id,problem,target,"bijective",predicted,decode,encode,
                     {"source":"Rubin 1974 section 3 p576","tiny_case":constant})


def underlying_connectivity(graph):
    """Iterative Tarjan: articulation vertices and underlying component count."""
    n = graph.nvertices
    adjacency = [set() for _ in range(n)]
    for u,v in graph.edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    order = [tuple(sorted(row)) for row in adjacency]
    discovery,low,parent,children = [-1]*n,[-1]*n,[-1]*n,[0]*n
    cuts,components,tick = set(),0,0
    for root in range(n):
        if discovery[root] != -1: continue
        components += 1
        discovery[root]=low[root]=tick
        tick += 1
        stack = [(root,iter(order[root]))]
        while stack:
            u,neighbors = stack[-1]
            try:
                v = next(neighbors)
            except StopIteration:
                stack.pop()
                p = parent[u]
                if p == -1:
                    if children[u]>1: cuts.add(u)
                else:
                    low[p]=min(low[p],low[u])
                    if parent[p] != -1 and low[u]>=discovery[p]: cuts.add(p)
                continue
            if discovery[v] == -1:
                parent[v]=u
                children[u]+=1
                discovery[v]=low[v]=tick
                tick+=1
                stack.append((v,iter(order[v])))
            elif v != parent[u]:
                low[u]=min(low[u],discovery[v])
    return tuple(sorted(cuts)),components


def spanning_path_messages(graph,boundary):
    """Counts for a SINGLE spanning-path interface, not all multi-path states.

    Preserve both ordered boundary directions for U graphs even though the
    native path enumerator quotients reversal. A two-terminal component can
    therefore retain its exact multiplicity after skeleton contraction.
    """
    boundary = tuple(boundary)
    if len(set(boundary)) != len(boundary) or any(type(v) is not int or not 0<=v<graph.nvertices for v in boundary):
        raise ValueError("distinct valid boundary vertices required")
    result = {(u,v):0 for u in boundary for v in boundary if u != v or graph.nvertices == 1}
    for path in paths(HamiltonianPath(graph)):
        if not path: continue
        key=(path[0],path[-1])
        if key in result: result[key]+=1
        if not graph.directed and len(path)>1 and key[::-1] in result:
            result[key[::-1]]+=1
    return result
