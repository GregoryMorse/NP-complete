"""Graph-isomorphism fixtures with explicit flip structure."""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial, prod

from np.graphs import Graph


def four_vertex_flip_graph():
    """An uncolored graph whose main four-vertex cell acts by translations."""
    edges = [(6, 7), (8, 9), (8, 10), (9, 10)]
    for difference in (1, 2, 3):
        pairs = [(u, u ^ difference) for u in range(4) if u < (u ^ difference)]
        for i, (u, v) in enumerate(pairs):
            anchor = 4 + 2 * (difference - 1) + i
            edges.extend(((u, anchor), (v, anchor)))
    return Graph(11, tuple(edges), directed=False)


def prism(size):
    """The cubic graph of two cycles connected vertex by vertex."""
    if size < 3:
        raise ValueError("prism needs at least three vertices per cycle")
    edges = tuple((start + u, start + (u + 1) % size) for start in (0, size) for u in range(size))
    return Graph(2 * size, edges + tuple((u, size + u) for u in range(size)), directed=False)


def colored_cfi(base, *, twisted_edge=None):
    """The colored cubic Cai-Furer-Immerman construction."""
    adjacency = base.adjacency
    if base.directed or any(len(row) != 3 for row in adjacency):
        raise ValueError("CFI fixture requires an undirected cubic base graph")
    if twisted_edge is not None and twisted_edge not in base.edges:
        raise ValueError("twist must identify a base edge in increasing order")
    edges = []
    colors = []
    for vertex in range(base.nvertices):
        first = 10 * vertex
        colors.extend(4 * vertex + i for i in (0, 0, 1, 1, 2, 2, 3, 3, 3, 3))
        for j, mask in enumerate((0, 3, 5, 6)):
            for i in range(3):
                edges.append((first + 6 + j, first + 2 * i + ((mask >> i) & 1)))
    for u, v in base.edges:
        a = 10 * u + 2 * adjacency[u].index(v)
        b = 10 * v + 2 * adjacency[v].index(u)
        twist = int((u, v) == twisted_edge)
        edges.extend((a + bit, b + (bit ^ twist)) for bit in (0, 1))
    return Graph(10 * base.nvertices, tuple(edges), directed=False), tuple(colors)


def translation_ring(bits, *, twisted=False):
    """An uncolored ring of three binary-word classes with anchored coordinate pairs."""
    if type(bits) is not int or bits < 3:
        raise ValueError("translation ring needs at least three coordinate bits")
    width = 1 << bits
    anchor_start = 3 * width
    port_start = anchor_start + 3 * bits
    leaf = port_start + 6 * bits
    edges = [(anchor_start, leaf)]
    edges.extend((a, a + 1) for a in range(anchor_start, port_start - 1))
    for panel in range(3):
        for axis in range(bits):
            coordinate = panel * bits + axis
            anchor = anchor_start + coordinate
            port = port_start + 2 * coordinate
            edges.extend(((anchor, port), (anchor, port + 1)))
            edges.extend((panel * width + x, port + ((x >> axis) & 1)) for x in range(width))
        following = ((panel + 1) % 3) * width
        shift = int(twisted and panel == 0)
        edges.extend((panel * width + x, following + (x ^ shift)) for x in range(width))
    return Graph(leaf + 1, tuple(edges), directed=False)


def regular_cores_with_switches(switches, *, arm_length=0):
    """Rook and Shrikhande cores with independent, nonuniformly linked swaps."""
    if type(switches) is not int or switches < 1:
        raise ValueError("at least one switch required")
    if type(arm_length) is not int or arm_length < 0:
        raise ValueError("arm length must be nonnegative")
    core = 2 * switches
    connector = core + 16
    anchor = connector + 4 * switches
    leaf = anchor + switches + 1
    arm = leaf + switches + 1
    n = arm + 2 * arm_length * switches

    shared = [(anchor, core + u) for u in range(16)]
    shared.extend((anchor + i, anchor + i + 1) for i in range(switches))
    shared.extend((anchor + i, leaf + i) for i in range(switches + 1))
    shared.extend((connector + x, core + u) for x in range(4) for u in range(16) if x % 2 == u // 8)
    swaps = []
    for i in range(switches):
        pair = 2 * i
        block = connector + 4 * i
        shared.extend((anchor + i + 1, pair + bit) for bit in range(2))
        shared.extend((pair + x // 2, block + x) for x in range(4))
        if i:
            shared.extend((block - 4 + x, block + y) for x in range(4) for y in range(4) if x % 2 == y % 2)
        permutation = list(range(n))
        permutation[pair:pair + 2] = (pair + 1, pair)
        permutation[block:block + 4] = (block + 2, block + 3, block, block + 1)
        previous = pair
        for j in range(arm_length):
            rung = arm + 2 * (i * arm_length + j)
            shared.extend((previous + bit, rung + bit) for bit in range(2))
            permutation[rung:rung + 2] = rung + 1, rung
            previous = rung
        if arm_length:
            shared.append((previous, previous + 1))
        swaps.append(tuple(permutation))

    pairs = tuple(combinations(range(16), 2))
    rook = ((core + u, core + v) for u, v in pairs if u // 4 == v // 4 or u % 4 == v % 4)
    steps = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
    shrikhande = ((core + u, core + v) for u, v in pairs if ((v // 4 - u // 4) % 4, (v % 4 - u % 4) % 4) in steps)
    return Graph(n, tuple(shared) + tuple(rook), False), Graph(n, tuple(shared) + tuple(shrikhande), False), tuple(swaps)


def matching_group_lift(dimensions, *, copies=1, change_order=False):
    """An uncolored matching lift of the regular action of a product of S3 groups."""
    if type(dimensions) is not int or dimensions < 1 or type(copies) is not int or copies < 1:
        raise ValueError("positive group dimension and copy count required")
    group = tuple(permutations(range(3)))
    index = {p: i for i, p in enumerate(group)}
    words = tuple(product(range(6), repeat=dimensions))
    positions = {word: i for i, word in enumerate(words)}
    width = copies * len(words)
    roles = 1 + 4 * dimensions
    anchor = roles * width
    leaf = anchor + roles
    edges = [(anchor, leaf)]
    edges.extend((a, a + 1) for a in range(anchor, leaf - 1))
    for role in range(roles):
        edges.extend((anchor + role, role * width + x) for x in range(width))
    for axis in range(dimensions):
        rotate = (0, 2, 1) if change_order and axis == 0 else (1, 2, 0)
        for kind, generator in enumerate(((1, 0, 2), rotate)):
            first = (1 + 4 * axis + 2 * kind) * width
            second = first + width
            translate = tuple(index[tuple(generator[u] for u in p)] for p in group)
            for x, word in enumerate(words):
                shifted = word[:axis] + (translate[word[axis]],) + word[axis + 1:]
                for c in range(copies):
                    a = c * len(words) + x
                    b = c * len(words) + positions[shifted]
                    edges.extend(((a, first + a), (first + a, second + a), (second + a, b)))
    return Graph(leaf + 1, tuple(edges), directed=False)


def matching_group_coupling(quotient, *, changed_edge=None):
    """Couple S3 matching components along the arcs of a small graph."""
    if changed_edge is not None and changed_edge not in quotient.edges:
        raise ValueError("changed interface must be an edge of the quotient")
    lift = matching_group_lift(1, copies=quotient.nvertices)
    edges = list(lift.edges)
    if quotient.directed:
        edges.extend((v, u) for u, v in lift.edges)
    parity = tuple(sum(p[i] > p[j] for i, j in combinations(range(3), 2)) % 2
                   for p in permutations(range(3)))
    for a, b in quotient.edges:
        changed = (a, b) == changed_edge
        for x, y in product(range(6), repeat=2):
            allowed = (y - x) % 6 < 3 if changed else parity[x] == parity[y]
            if allowed:
                edges.append((6 * a + x, 6 * b + y))
    return Graph(lift.nvertices, tuple(edges), quotient.directed)


def _matched_layers(graph):
    width = graph.nvertices
    if not width:
        return Graph(1, (), False)
    first, second = 2 * width, 2 * width + 1
    edges = [(first, second), (first, second + 1), (second, second + 2), (second + 2, second + 3)]
    for x in range(width):
        edges.extend(((first, x), (second, width + x), (x, width + x)))
    for u, v in graph.edges:
        edges.extend(((u, v), (width + u, width + v)))
    return Graph(2 * width + 5, tuple(edges), False)


def matching_double(graph, *, twin_count=3):
    """Encode any undirected graph using pairs joined by reversible matchings."""
    if graph.directed or type(twin_count) is not int or twin_count < 2:
        raise ValueError("an undirected graph and at least two twins required")
    edges = tuple((twin_count * u + i, twin_count * v + j)
                  for u, v in graph.edges for i in range(twin_count) for j in range(twin_count))
    expanded = Graph(twin_count * graph.nvertices, edges, False)
    classes = Counter(graph.adjacency)
    multiplier = prod(factorial(twin_count * size) // factorial(size) for size in classes.values())
    return _matched_layers(expanded), multiplier


def matching_incidence_cover(graph):
    """Preserve GI with a bipartite, 2-degenerate quotient of matching pairs."""
    if graph.directed:
        raise ValueError("an undirected graph required")
    n, m = graph.nvertices, len(graph.edges)
    edges = [(u, n + 3 * u + i) for u in range(n) for i in range(3)]
    for i, (u, v) in enumerate(graph.edges):
        for middle in (4 * n + 2 * i, 4 * n + 2 * i + 1):
            edges.extend(((u, middle), (v, middle)))
    incidence = Graph(4 * n + 2 * m, tuple(edges), False)
    return _matched_layers(incidence), 2**m * 6**n
