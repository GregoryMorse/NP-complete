"""Unsigned b-bit weighted undirected TSP decision instances and native tours."""

from dataclasses import dataclass
from itertools import permutations

from .graphs import Graph
from .reductions import Reduction


@dataclass(frozen=True)
class TSPSize:
    vertices: int
    edges: int
    weight_bits: int
    budget_bits: int


@dataclass(frozen=True)
class TSP:
    weights: tuple[tuple[int, ...], ...]
    budget: int
    bit_width: int
    budget_bits: int

    def __post_init__(self):
        object.__setattr__(self, "weights", tuple(tuple(row) for row in self.weights))
        n = len(self.weights)
        if any(type(x) is not int or x < 1 for x in (self.bit_width, self.budget_bits)):
            raise ValueError("positive integer bit widths required")
        if type(self.budget) is not int or not 0 <= self.budget < (1 << self.budget_bits):
            raise ValueError("budget does not fit its declared unsigned bit width")
        if any(len(row) != n for row in self.weights):
            raise ValueError("square matrix required")
        if any(type(w) is not int or not 0 <= w < (1 << self.bit_width) for row in self.weights for w in row):
            raise ValueError("weight does not fit its declared unsigned bit width")
        if any(self.weights[u][u] != 0 or any(self.weights[u][v] != self.weights[v][u] for v in range(n))
               for u in range(n)):
            raise ValueError("symmetric weights and zero diagonal required")

    @property
    def nvertices(self):
        return len(self.weights)

    @property
    def size(self):
        n = self.nvertices
        return TSPSize(n, n*(n-1)//2, self.bit_width, self.budget_bits)

    @property
    def parameters(self):
        n = self.nvertices
        return {"n_v": n, "m_e": n*(n-1)//2, "b_w": self.bit_width,
                "B": self.budget, "b_B": self.budget_bits,
                "integer_payload_bits": n*(n-1)//2*self.bit_width+self.budget_bits,
                "signed_weights": False, "complete": True,
                "tour_sum_bound": n*((1 << self.bit_width)-1)}

    def accepts(self, tour):
        n = self.nvertices
        if n < 3 or len(tour) != n or any(type(v) is not int for v in tour):
            return False
        if set(tour) != set(range(n)) or tour[0] != 0 or tour[1] > tour[-1]:
            return False
        return sum(self.weights[tour[i]][tour[(i+1)%n]] for i in range(n)) <= self.budget


def tours(problem: TSP):
    """Native bounded-cost DFS, valid for nonnegative unsigned weights."""
    n = problem.nvertices
    if n < 3:
        return
    minimum=min(problem.weights[a][b] for a in range(n) for b in range(a+1,n))
    if problem.budget<n*minimum:return
    if problem.budget==n*minimum:
        # Every edge must attain the global minimum. The native cycle engine
        # supplies degree propagation and subtour exclusion on this support.
        from .graphs import cycles
        support=Graph(n,tuple((a,b) for a in range(n) for b in range(a+1,n) if problem.weights[a][b]==minimum),False)
        yield from cycles(support)
        return
    stack = [((0,), 1, 0)]
    while stack:
        path, visited, cost = stack.pop()
        if len(path) == n:
            if path[1] < path[-1] and cost + problem.weights[path[-1]][0] <= problem.budget:
                yield path
            continue
        for v in reversed(range(1, n)):
            if not (visited & (1 << v)):
                next_cost = cost + problem.weights[path[-1]][v]
                if next_cost+minimum*(n-len(path)) <= problem.budget:
                    stack.append((path+(v,), visited | (1 << v), next_cost))


def brute_tours(problem: TSP):
    for tail in permutations(range(1, problem.nvertices)):
        tour = (0,) + tail
        if problem.accepts(tour):
            yield tour


def hamiltonian_to_tsp(graph: Graph, *, zero_one=True) -> Reduction:
    """Exact same-tour encoding; 0/1 costs minimize the unsigned payload.

    Set zero_one=False for positive 1/2 costs and a metric target.
    """
    if graph.directed:
        raise ValueError("undirected source required")
    if type(zero_one) is not bool:
        raise ValueError("zero_one must be Boolean")
    n = graph.nvertices
    edges = set(graph.edges)
    base = 0 if zero_one else 1
    weights = tuple(tuple(0 if u == v else (base if (min(u,v),max(u,v)) in edges else base+1)
                          for v in range(n)) for u in range(n))
    weight_bits = 1 if zero_one else 2
    budget_bits = 1 if zero_one else max(1, n.bit_length())
    target = TSP(weights, n*base, weight_bits, budget_bits)
    def checked(tour):
        if not graph.accepts(tour) or not target.accepts(tour):
            raise ValueError("invalid source/target tour")
        return tuple(tour)
    return Reduction("H05Z" if zero_one else "H05", "undirected-hamiltonian-cycle", "tsp", graph, target,
                     "bijective", TSPSize(n, n*(n-1)//2, weight_bits, budget_bits), checked, checked,
                     {"zero_one": zero_one, "positive_metric_guaranteed": not zero_one})


def tsp_to_cnf(problem:TSP,*,width_three=False,degree_encoding="auto") -> Reduction:
    """Edge-set witnesses, functional reachability, and binary cost arithmetic.

    No integer-sized unary expansion; all auxiliary values are functional.
    Edge sets automatically quotient tour rotation/reversal.
    """
    from .circuits import CircuitCNF
    from .model import CNF,CNFSize
    from .graphs import canonical_cycle
    from .tsp_sizes import tsp_cnf_size
    if degree_encoding not in ("auto","direct","counter"):
        raise ValueError("unknown degree encoding")
    n=problem.nvertices
    target_id="3sat" if width_three else "sat"
    options={"width_three":width_three,"degree_encoding":degree_encoding}
    if n<3:
        target=CNF(0,((),))
        def invalid(_):raise ValueError("no tour on fewer than three vertices")
        return Reduction("T01", "tsp",target_id,problem,target,"bijective",CNFSize(0,1,0),invalid,invalid,
                         {"options":options,"edge_variables":{},"hamiltonian_certificate":"fixed_unsatisfiable"})
    resolved=("counter" if n>=(6 if width_three else 8) else "direct") if degree_encoding=="auto" else degree_encoding
    edges=tuple((u,v) for u in range(n) for v in range(u+1,n))
    variables={edge:i+1 for i,edge in enumerate(edges)}
    emitter=CircuitCNF(len(edges),width_three=width_three)
    for u in range(n):
        incident=tuple(variables[min(u,v),max(u,v)] for v in range(n) if u!=v)
        emitter.exactly_two(incident,encoding=resolved)
    # On 3..5 vertices every simple degree-two spanning graph is connected.
    if n>=6:
        previous=(-emitter.false,)+(emitter.false,)*(n-1)
        for _ in range(n-1):
            following=[-emitter.false]
            for u in range(1,n):
                incoming=[emitter.and_gate(variables[min(u,v),max(u,v)],previous[v])
                          for v in range(n) if v!=u]
                following.append(emitter.or_gate((previous[u],)+tuple(incoming)))
            previous=tuple(following)
        for literal in previous[1:]:emitter.clause((literal,))
    bound=n*((1 << problem.bit_width)-1)
    arithmetic=problem.budget<bound
    width=problem.bit_width+(n-1).bit_length()
    if arithmetic:
        total=(emitter.false,)*width
        for edge,variable in variables.items():
            u,v=edge
            cost=problem.weights[u][v]
            term=tuple(variable if bit<problem.bit_width and cost & (1 << bit) else emitter.false
                       for bit in range(width))
            total=emitter.add_words(total,term)
        emitter.at_most_constant(total,problem.budget)
    target=emitter.finish()
    predicted=tsp_cnf_size(problem,width_three=width_three,degree_encoding=degree_encoding)
    def encode(tour):
        if not problem.accepts(tour):raise ValueError("invalid canonical source tour")
        selected={tuple(sorted((u,tour[(i+1)%n]))) for i,u in enumerate(tour)}
        result=emitter.evaluate(tuple(edge in selected for edge in edges))
        if not target.accepts(result):raise AssertionError("TSP circuit encoder invariant failed")
        return result
    def decode(bits):
        if not target.accepts(bits):raise ValueError("invalid full target assignment")
        adjacency=[[] for _ in range(n)]
        for (u,v),variable in variables.items():
            if bits[variable-1]:
                adjacency[u].append(v)
                adjacency[v].append(u)
        if any(len(row)!=2 for row in adjacency):raise AssertionError("degree invariant failed")
        path=[0]
        previous,current=0,min(adjacency[0])
        while current!=0 and len(path)<=n:
            path.append(current)
            other=next(v for v in adjacency[current] if v!=previous)
            previous,current=current,other
        result=canonical_cycle(path,directed=False)
        if len(path)!=n or current!=0 or not problem.accepts(result) or encode(result)!=tuple(bits):
            raise AssertionError("connectivity/arithmetic/unique-extension invariant failed")
        return result
    return Reduction("T01","tsp",target_id,problem,target,"bijective",predicted,decode,encode,
                     {"options":options,"degree_encoding_resolved":resolved,"edge_variables":variables,
                      "arithmetic":arithmetic,"accumulator_bits":width,
                      "hamiltonian_certificate":"degree_two_and_bounded_functional_reachability",
                      "gate_definitions":tuple(emitter.gates)})
