"""Raw endpoint classification. Never convert a negative result into a registry edge."""

from itertools import product
from np.graphs import Graph
from np.lab import oracle_models, relation_ids
from np.model import CNF
from np.routing import route_coverage, route_registry
from np.testing.fixtures import cases

NAE = ('nae-3sat', 'positive-nae-3sat')
FIXED = '3-coloring'
VARIABLE = 'graph-coloring'


def probes():
    """Small independently enumerable instances with two or three witnesses."""
    from np.classic import BinaryILP, ExactCover, VertexSubset
    from np.families.color_lists import Precoloring3
    from np.families.csp import FiniteCSP
    from np.families.deletions import GraphDeletion
    from np.families.graph_maps import GraphMapping
    from np.families.models import (CircuitSAT, Coloring, Knapsack, MaxCut, MaxSAT, Partition,
        STPath, SteinerTree, SubsetSum, TripleFormula, WeightedMaxSAT)
    from np.families.quadratic import QUBO
    from np.families.set_matching import ExactThreeCover, PerfectThreeMatching, SetPacking, ThreeMatching
    from np.families.walks import LongestWalk
    from np.rubin import HamiltonianPath
    from np.set_cover import BoundedSetSystem
    from np.tsp import TSP

    results = {(c.problem, c.expected_count): c.instance for c in cases().values()
               if c.expected_count in (2, 3)}
    point = Graph(1, (), False)
    pair = Graph(2, (), False)
    edge = Graph(2, ((0,1),), False)
    two = CNF(1, ())
    three = CNF(2, ((1,2),))
    ring = Graph(5, ((0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3)), False)
    tri = Graph(3, ((0,1),(1,2),(2,0)), True)
    triples = tuple(t for t in product(range(2), repeat=3) if t[0:2] != (1,1) and t[0:2] != (0,0))
    # Three complementary pairs of triples on a 2 x 2 x 2 board.
    board = PerfectThreeMatching(2, tuple(t for t in product(range(2), repeat=3)
                                        if len(set(t)) > 1))
    by_two = {
        'sat':two, '3sat':two, 'undirected-hamiltonian-cycle':ring,
        'binary-ilp':BinaryILP(1, (), (), 1, 1),
        'clique':VertexSubset(pair, 1, 'clique'),
        'set-cover':BoundedSetSystem(0, ((),), 1, 'set-cover'),
        'hitting-set':BoundedSetSystem(1, (), 1, 'hitting-set'),
        VARIABLE:Coloring(point, 2), 'partition':Partition((1,1,2,2), 2),
        'max-cut':MaxCut(pair, 0), 'maxsat':MaxSAT(two, 0),
        'undirected-hamiltonian-path':HamiltonianPath(Graph(4, ((0,1),(1,2),(0,2),(2,3)),False)),
        'steiner-tree':SteinerTree(edge, (1,), (0,), 1, 1, 1),
        '3-dimensional-matching':ThreeMatching((2,2,2), triples, 2),
        'positive-1-in-3sat':TripleFormula(1, (), 'positive-1-in-3sat'),
        'positive-nae-3sat':TripleFormula(1, (), 'positive-nae-3sat'),
        'circuit-sat':CircuitSAT(2, (), 0),
        'precoloring-extension-3':Precoloring3(edge, ((0,0),)),
        'longest-path':LongestWalk(pair, 1, 'longest-path'),
        'longest-cycle':LongestWalk(ring, 5, 'longest-cycle'),
    }
    for s in ('graph-homomorphism','induced-subgraph-isomorphism'):
        by_two[s] = GraphMapping(point, pair, s)
    for s in ('feedback-vertex-set','odd-cycle-transversal'):
        by_two[s] = GraphDeletion(point, 1, s)
    by_three = {
        'directed-hamiltonian-cycle':Graph(4, ((0,1),(0,2),(0,3),(1,0),(1,2),(2,0),(2,3),(3,0),(3,1)), True),
        'exact-cover':ExactCover(1, ((0,),)*3), 'subset-sum':SubsetSum((1,1,1), 1, 1, 1),
        'knapsack':Knapsack((1,1),(1,1), 1, 0, 1, 1, 1, 1),
        'maxsat':MaxSAT(three, 1), 'weighted-partial-maxsat':WeightedMaxSAT(three,(1,),(True,),0,1,1),
        'directed-hamiltonian-path':HamiltonianPath(tri),
        'set-packing':SetPacking(1, ((0,),)*3, 1),
        'x3c':ExactThreeCover(6, board.sets), 'perfect-3-dimensional-matching':board,
        'qubo-threshold':QUBO(2, (-1,-1), (), 0,-1,1,1,1),
        'precoloring-extension-3':Precoloring3(point),
    }
    for s in ('finite-csp', 'binary-csp'):
        by_three[s] = FiniteCSP(((0,1,2),), (), s)
    for n, rows in ((2, by_two), (3, by_three)):
        g = ring if n == 2 else Graph(4, tuple((a,b) for a in range(4) for b in range(a)), False)
        rows['tsp'] = TSP(tuple(tuple(int(i != j and j not in g.adjacency[i])
                                     for j in range(g.nvertices)) for i in range(g.nvertices)), 0, 1, 1)
        # Permute the intermediate vertices around a directed cycle, or freely on two vertices.
        arcs = tri.edges if n == 3 else ((0,1),(1,0))
        rows['st-directed-hamiltonian-path'] = STPath(Graph(n+2, arcs +
            tuple((n,i) for i in range(n)) + tuple((i,n+1) for i in range(n)), True), n, n+1)
        results.update({(s,n):p for s,p in rows.items()})
    return results


def pad(p):
    """One all-false dummy or any model and one free bit, hence 1 + 2 #p."""
    sel = p.nvars + 1
    return CNF(sel+1, tuple((-sel, *c) for c in p.clauses)
               + tuple((sel, -i) for i in (*range(1,sel), sel+1)))


def pad_offset(p, offset):
    """Make 1 + 2*(#p + offset) models using a binary dummy branch."""
    if type(offset) is not int or offset < 1:
        raise ValueError('positive offset required')
    sel = p.nvars + 1
    width = (offset - 1).bit_length()
    bits = range(sel + 1, sel + 1 + width)
    rows = [(-sel, *c) for c in p.clauses]
    rows.extend((-sel, -i) for i in bits)
    rows.extend((sel, -i) for i in range(1,sel))
    # On the dummy branch require the binary word to be at most offset-1.
    # At every zero of the bound, forbid matching the prefix then writing 1.
    different = []
    for j in reversed(range(width)):
        v = bits[j]
        one = ((offset-1) >> j) & 1
        if not one:
            rows.append((sel, *different, -v))
        different.append(-v if one else v)
    return pad(CNF(sel + width, tuple(rows)))


def recover_from_palettes(p, palette):
    """Conditional #SAT algorithm. palette(q) must give the number of labels
    of a raw graph with 2*#q colorings. No coloring oracle is used.
    """
    modulus, residue = 1, 0
    limit = 1 << p.nvars
    while modulus <= limit:
        k = palette(pad_offset(p, modulus - residue))
        if type(k) is not int or k < 3 or k % 4 == 0:
            raise ValueError('incompatible palette for twice an odd count greater than one')
        d = k if k % 2 else k//2
        # #p = residue + modulus*q.  d divides 1 + 2*modulus*(q+1).
        digit = (-1 - pow(2*modulus, -1, d)) % d
        residue += modulus*digit
        modulus *= d
        if residue > limit:
            raise ValueError('palette contradicts the assignment bound')
    return residue


def exactly_two(p):
    """Decide exactly two proper labeled colorings without counting arbitrary graphs."""
    if p.kind not in (FIXED, VARIABLE):
        raise ValueError('raw labeled coloring required')
    if p.colors != 2 or not p.graph.nvertices:
        return False
    colors = {0:0}
    todo = [0]
    adj = p.graph.adjacency
    while todo:
        i = todo.pop()
        for j in adj[i]:
            if j not in colors:
                colors[j] = 1 - colors[i]
                todo.append(j)
            elif colors[j] == colors[i]:
                return False
    return len(colors) == p.graph.nvertices


def classify(data):
    ids = data['frontier']['implemented_problem_ids']
    routes = route_registry()
    raw = route_coverage(len(ids), problem_ids=ids, data=data, routes=routes)
    sat = {r['target']: r for r in raw['cells'] if r['source']=='sat'}
    steps = {r['id']:r['steps'] for r in routes['routes']}
    probes_by_key = probes()
    gaps = []
    for c in raw['cells']:
        if c['status'] != 'missing':
            continue
        s, t = c['source'], c['target']
        row = dict(source=s, target=t)
        if t in (*NAE, FIXED):
            n = 2 if t == FIXED else 3
            p = probes_by_key[s,n]
            words = list(oracle_models(p))
            if s not in relation_ids(p) or len(words) != n or len(set(words)) != n or not all(map(p.accepts,words)):
                raise AssertionError((s, n, p, words))
            row.update(status='impossible', excluded_count=n)
        elif t == VARIABLE:
            if s in NAE:
                path = ['B03-sat-nae-3sat']
                if s == NAE[1]:
                    path = steps['C25-factor-sat-positive-nae-3sat']
                row.update(status='would_compute_SAT_count_in_FP', sat_prefix=path,
                           readout='adaptive_palette', sat_factor=2)
            else:
                r = sat[s]
                path = ([r['direct_variants'][0]] if r['direct_variants']
                        else steps[r['composed_fallbacks'][0]])
                row.update(status='would_compute_SAT_count_in_FP', sat_prefix=path,
                           readout='odd_edgeless', sat_factor=1)
        else:
            raise ValueError((s,t))
        gaps.append(row)
    return gaps
