"""Direct Hamiltonian encodings and explicit witness maps."""

from .graphs import Graph, GraphSize, canonical_cycle
from .model import CNF, CNFSize
from .reductions import Reduction


def _orbit_encode(cycle, tag, *, rooted, reversal):
    """Reversal phase followed by rotation; zero's position is the rotation tag."""
    n = len(cycle)
    factor = (2 if reversal else 1) * (1 if rooted else n)
    if type(tag) is not int or not 0 <= tag < factor:
        raise ValueError("invalid cycle orbit tag")
    phase, offset = (tag, 0) if rooted else divmod(tag, n)
    order = tuple(cycle)
    if phase:
        order = order[:1] + order[:0:-1]
    return order[-offset:] + order[:-offset] if offset else order


def _orbit_decode(order, *, rooted, reversal):
    offset = order.index(0)
    forward = order[offset:] + order[:offset]
    phase = int(reversal and forward[1] > forward[-1])
    cycle = forward[:1] + forward[:0:-1] if phase else forward
    return cycle, phase if rooted else phase * len(order) + offset


def graph_identity(graph: Graph) -> Reduction:
    problem_id = "directed-hamiltonian-cycle" if graph.directed else "undirected-hamiltonian-cycle"

    def checked(cycle):
        if not graph.accepts(cycle):
            raise ValueError("invalid canonical Hamiltonian cycle")
        return tuple(cycle)

    return Reduction("H00", problem_id, problem_id, graph, graph, "bijective", graph.size, checked, checked)


def cycle_to_cnf(graph: Graph, *, root=True, canonical_orientation=True, width_three=False) -> Reduction:
    """Position matrix with raw pairwise exactly-one constraints.

    width_three inlines fully defined prefix gates while emitting clauses;
    no intermediate SAT instance is built or dispatched through a reducer.
    Unrooted/uncanonical alternatives retain their multiplicity explicitly.
    """
    n = graph.nvertices
    if any(type(flag) is not bool for flag in (root, canonical_orientation, width_three)):
        raise ValueError("encoding options must be Boolean")
    if not graph.directed and canonical_orientation and not root:
        raise ValueError("orientation-canonical encoding requires a fixed root")
    source_id = "directed-hamiltonian-cycle" if graph.directed else "undirected-hamiltonian-cycle"
    target_id = "3sat" if width_three else "sat"
    bijective = root and (graph.directed or canonical_orientation)
    small = n < (2 if graph.directed else 3)
    factor = 1 if small else (1 if root else n) * (1 if graph.directed or canonical_orientation else 2)
    metadata = {"root": root, "canonical_orientation": canonical_orientation,
                "width_three": width_three, "count_factor": factor,
                "tag_convention": "phase*n+position_of_zero; omit fixed coordinates"}
    if small:
        target = CNF(0, ((),))
        def invalid(_):
            raise ValueError("this graph has no Hamiltonian cycle")
        def invalid_tagged(_, __):
            raise ValueError("this graph has no Hamiltonian cycle")
        return Reduction("H01-3" if width_three else "H01", source_id, target_id, graph,
                         target, "bijective" if bijective else "constant_factor",
                         target.size, invalid, invalid, metadata, invalid_tagged, invalid)
    output = []
    gates = []
    next_var = n * n + 1

    def var(vertex, position):
        return vertex * n + position + 1

    def emit(clause):
        nonlocal next_var
        if not width_three or len(clause) <= 3:
            output.append(tuple(clause))
            return
        prefix = clause[0]
        for literal in clause[1:-2]:
            z = next_var
            next_var += 1
            output.extend(((prefix, literal, -z), (-prefix, z), (-literal, z)))
            gates.append((prefix, literal, z))
            prefix = z
        output.append((prefix, clause[-2], clause[-1]))

    for u in range(n):
        emit(tuple(var(u, p) for p in range(n)))
        emit(tuple(var(v, u) for v in range(n)))
        for a in range(n):
            for b in range(a + 1, n):
                emit((-var(u, a), -var(u, b)))
                emit((-var(a, u), -var(b, u)))
    adjacency = graph.adjacency
    for u in range(n):
        for v in range(n):
            if u != v and v not in adjacency[u]:
                for p in range(n):
                    emit((-var(u, p), -var(v, (p + 1) % n)))
    if root:
        emit((var(0, 0),))
    orientation_clauses = 0
    if not graph.directed and canonical_orientation:
        for u in range(1, n):
            for v in range(1, u):
                emit((-var(u, 1), -var(v, n - 1)))
                orientation_clauses += 1
    target = CNF(next_var - 1, tuple(output))
    arcs = len(graph.edges) * (1 if graph.directed else 2)
    q = n * (n - 1) - arcs
    pairs = n * (n - 1) // 2
    excess = 2 * n * max(n - 3, 0) if width_three else 0
    predicted = CNFSize(n*n + excess,
                        2*n + 2*n*pairs + n*q + int(root) + orientation_clauses + 3*excess,
                        2*n*n + 4*n*pairs + 2*n*q + int(root) + 2*orientation_clauses + 6*excess)

    def decode(bits):
        return decode_tagged(bits)[0]

    def decode_tagged(bits):
        if not target.accepts(bits):
            raise ValueError("invalid satisfying full assignment")
        path = tuple(next(u for u in range(n) if bits[var(u, p)-1]) for p in range(n))
        return _orbit_decode(path, rooted=root, reversal=not graph.directed and not canonical_orientation)

    def encode(cycle):
        return encode_tagged(cycle, 0)

    def encode_tagged(cycle, tag):
        if not graph.accepts(cycle):
            raise ValueError("invalid canonical Hamiltonian cycle")
        order = _orbit_encode(cycle, tag, rooted=root, reversal=not graph.directed and not canonical_orientation)
        bits = [False] * (n*n)
        for p, u in enumerate(order):
            bits[var(u, p)-1] = True
        for a, b, z in gates:
            bits.append((bits[abs(a)-1] == (a > 0)) or (bits[abs(b)-1] == (b > 0)))
        return tuple(bits)

    return Reduction("H01-3" if width_three else "H01", source_id, target_id, graph, target,
                     "bijective" if bijective else "constant_factor", predicted, decode, encode,
                     metadata, encode_tagged, decode_tagged)


def directed_to_undirected(graph: Graph) -> Reduction:
    """Split each vertex into in-middle-out; undirected reversal is canonical."""
    if not graph.directed:
        raise ValueError("directed source required")
    n = graph.nvertices
    if n < 2:
        target = Graph(0, (), False)
        def invalid(_):
            raise ValueError("no source or target cycles")
        return Reduction("H02", "directed-hamiltonian-cycle", "undirected-hamiltonian-cycle",
                         graph, target, "bijective", target.size, invalid, invalid)
    edges = [(3*u, 3*u+1) for u in range(n)] + [(3*u+1, 3*u+2) for u in range(n)]
    edges.extend((3*u+2, 3*v) for u, v in graph.edges)
    target = Graph(3*n, tuple(edges), False)

    def encode(cycle):
        if not graph.accepts(cycle):
            raise ValueError("invalid source cycle")
        return canonical_cycle(tuple(v for u in cycle for v in (3*u, 3*u+1, 3*u+2)), directed=False)

    def decode(cycle):
        if not target.accepts(cycle):
            raise ValueError("invalid target cycle")
        # Choose the orientation traversing root's in-middle-out path.
        traversal = cycle if cycle[1] == 1 else (cycle[0],) + cycle[:0:-1]
        decoded = tuple(traversal[i] // 3 for i in range(0, 3*n, 3))
        if not graph.accepts(decoded):
            raise AssertionError("split-path decoding invariant failed")
        return decoded

    return Reduction("H02", "directed-hamiltonian-cycle", "undirected-hamiltonian-cycle",
                     graph, target, "bijective", GraphSize(3*n, 2*n+len(graph.edges)), decode, encode)


def undirected_to_directed(graph: Graph) -> Reduction:
    """Bidirected alternative: exactly two orientations per undirected cycle."""
    if graph.directed:
        raise ValueError("undirected source required")
    # Otherwise an undirected single edge would incorrectly become a 2-cycle.
    if graph.nvertices < 3:
        target = Graph(0, ())
    else:
        target = Graph(graph.nvertices, tuple(arc for u, v in graph.edges for arc in ((u, v), (v, u))))

    def decode(cycle):
        return decode_tagged(cycle)[0]

    def decode_tagged(cycle):
        if not target.accepts(cycle):
            raise ValueError("invalid target cycle")
        return _orbit_decode(cycle, rooted=True, reversal=True)

    def encode(cycle):
        return encode_tagged(cycle, 0)

    def encode_tagged(cycle, tag):
        if not graph.accepts(cycle):
            raise ValueError("invalid source cycle")
        return _orbit_encode(cycle, tag, rooted=True, reversal=True)

    return Reduction("H04D", "undirected-hamiltonian-cycle", "directed-hamiltonian-cycle",
                     graph, target, "constant_factor", target.size, decode, encode,
                     {"fiber_factor": 2, "count_factor": 2,
                      "tag_convention": "rooted reversal phase"}, encode_tagged, decode_tagged)


def cnf_to_directed_cycle(problem: CNF, *, source_id="sat", parsimonious=True) -> Reduction:
    return _cnf_to_cycle(problem, source_id=source_id, parsimonious=parsimonious, undirected=False)


def cnf_to_undirected_cycle(problem: CNF, *, source_id="sat", parsimonious=True) -> Reduction:
    """Emit forced in-middle-out paths directly for every Boolean port vertex."""
    return _cnf_to_cycle(problem, source_id=source_id, parsimonious=parsimonious, undirected=True)


def _cnf_to_cycle(problem: CNF, *, source_id, parsimonious, undirected) -> Reduction:
    """Direct gate/port construction with unique internal witnesses.

    Compile OR gates to three exact-one port constraints with fully determined
    slack bits. Each true port must visit its constraint vertex. A constraint
    vertex can be visited once, enforcing exactly one true occurrence.
    No SAT/3SAT intermediate reduction or solver is invoked.
    """
    if source_id not in ("sat", "3sat") or (source_id == "3sat" and not problem.is_3cnf):
        raise ValueError("invalid source problem/width")
    n, m, literal_count = problem.size.variables, problem.size.clauses, problem.size.literals
    target_id = "undirected-hamiltonian-cycle" if undirected else "directed-hamiltonian-cycle"
    construction_id = ("H06" if undirected else "H03") + ("" if parsimonious else "D")
    if undirected and n == 0 and m == 0:
        target = Graph(3, ((0, 1), (1, 2), (2, 0)), False)
        def encode_empty(bits):
            if not problem.accepts(bits):
                raise ValueError("expected the empty assignment")
            return (0, 1, 2)
        def decode_empty(cycle):
            if not target.accepts(cycle):
                raise ValueError("invalid target cycle")
            return ()
        return Reduction(construction_id, source_id, target_id, problem, target,
                         "bijective" if parsimonious else "decision_only", GraphSize(3, 3),
                         decode_empty, encode_empty if parsimonious else None,
                         {"constant_true": True})
    if any(not clause for clause in problem.clauses):
        target = Graph(0, (), not undirected)
        def invalid(_):
            raise ValueError("empty clause has no satisfying witness")
        return Reduction(construction_id, source_id, target_id, problem, target,
                         "bijective" if parsimonious else "decision_only", target.size, invalid,
                         invalid if parsimonious else None)
    if not parsimonious:
        return _cnf_to_cycle_decision(problem, source_id, undirected=undirected)
    constraints = []
    gates = []
    next_var = n + 1
    if m:
        zero, one = next_var, next_var + 1
        next_var += 2
        constraints.append((zero, zero, one))
        for clause in problem.clauses:
            prefix = clause[0]
            for literal in clause[1:]:
                z, u, v, w = range(next_var, next_var + 4)
                next_var += 4
                # z = prefix OR literal; u=(not prefix)-(not z), etc.
                from .families.boolean_gadgets import exact_one_or
                constraints.extend(exact_one_or(prefix,literal,z,u,v,w))
                gates.append((prefix, literal, z, u, v, w))
                prefix = z
            constraints.append((prefix, zero, zero))
        row_order = [zero, one] + list(range(1, n + 1)) + list(range(n + 3, next_var))
    else:
        row_order = list(range(1, n + 1))
    total_vars = next_var - 1
    target, layout = _port_graph(row_order, constraints, mandatory=True, undirected=undirected)
    rows = layout["rows"]
    constraint_count = len(constraints)
    occurrences_count = 3 * constraint_count
    predicted = (GraphSize(3*total_vars + 3*occurrences_count + constraint_count + 1,
                           6*total_vars + 7*occurrences_count + 1)
                 if total_vars else GraphSize(2, 2))
    if undirected:
        predicted = GraphSize(3*predicted.vertices, 2*predicted.vertices+predicted.edges)

    def internal_values(bits):
        values = [None] + list(bits)
        if m:
            values.extend((False, True))
        for left, right, z, u, v, w in gates:
            a, b = values[abs(left)] == (left > 0), values[abs(right)] == (right > 0)
            output = a or b
            slack_u, slack_v = output and not a, output and not b
            values.extend((output, slack_u, slack_v, not (slack_u or slack_v)))
        return values

    def encode(bits):
        if not problem.accepts(bits):
            raise ValueError("invalid source assignment")
        values = internal_values(bits)
        return _encode_ports(target, layout, values)

    def decode(cycle):
        if not target.accepts(cycle):
            raise ValueError("invalid target cycle")
        logical = _logical_cycle(cycle, layout)
        position = {v: i for i, v in enumerate(logical)}
        values = {v: position[row[0]] < position[row[-1]] for v, row in rows.items()}
        result = tuple(values[v] for v in range(1, n + 1))
        if not problem.accepts(result):
            raise AssertionError("decoded assignment violates source CNF")
        if encode(result) != tuple(cycle):
            raise AssertionError("nonunique or inconsistent gate traversal")
        return result

    return Reduction(construction_id, source_id, target_id, problem, target,
                     "bijective", predicted, decode, encode,
                     layout | {"constraints": tuple(constraints), "gates": tuple(gates),
                               "gate_count": len(gates), "internal_variables": total_vars})


class _PortEdges:
    """Emit target edges immediately; never materialize a directed instance for H06."""
    def __init__(self, undirected):
        self.undirected = undirected
        self.edges = set()

    def mapped(self, arc):
        u, v = arc
        return tuple(sorted((3*u+2, 3*v))) if self.undirected else (u, v)

    def add(self, arc):
        self.edges.add(self.mapped(arc))

    def update(self, arcs):
        for arc in arcs:
            self.add(arc)

    def remove(self, arc):
        self.edges.remove(self.mapped(arc))

    def finish(self, vertices):
        if self.undirected:
            self.edges.update((3*u, 3*u+1) for u in range(vertices))
            self.edges.update((3*u+1, 3*u+2) for u in range(vertices))
            return Graph(3*vertices, tuple(self.edges), False)
        return Graph(vertices, tuple(self.edges))


def _port_graph(row_order, constraints, *, mandatory, undirected=False):
    """Shared guarded-port emitter; separator vertices are correctness-critical."""
    occurrences = {v: [] for v in row_order}
    for index, clause in enumerate(constraints):
        for literal in clause:
            occurrences[abs(literal)].append((index, literal > 0))
    rows, cursor = {}, 1
    for variable in row_order:
        length = 3 * len(occurrences[variable]) + 2
        rows[variable] = tuple(range(cursor, cursor + length))
        cursor += length
    clause_vertices = tuple(range(cursor, cursor + len(constraints)))
    cursor += len(constraints)
    connectors = tuple(range(cursor, cursor + max(0, len(row_order) - 1)))
    cursor += len(connectors)
    terminal, edges = cursor, _PortEdges(undirected)
    for variable in row_order:
        row = rows[variable]
        for a, b in zip(row, row[1:]):
            edges.update(((a, b), (b, a)))
        for slot, (index, positive) in enumerate(occurrences[variable]):
            a, b = row[3*slot+1:3*slot+3]
            if not positive:
                a, b = b, a
            if mandatory:
                edges.remove((a, b))
            edges.update(((a, clause_vertices[index]), (clause_vertices[index], b)))
    if row_order:
        first = rows[row_order[0]]
        edges.update(((0, first[0]), (0, first[-1])))
        for bridge, left, right in zip(connectors, row_order, row_order[1:]):
            a, b = rows[left], rows[right]
            edges.update(((a[0], bridge), (a[-1], bridge), (bridge, b[0]), (bridge, b[-1])))
        last = rows[row_order[-1]]
        edges.update(((last[0], terminal), (last[-1], terminal)))
    else:
        edges.add((0, terminal))
    edges.add((terminal, 0))
    return edges.finish(terminal + 1), {
        "rows": rows, "row_order": tuple(row_order), "occurrences": occurrences,
        "clause_vertices": clause_vertices, "connectors": connectors, "terminal": terminal,
        "undirected_triples": undirected, "logical_vertices": terminal+1}


def _port_path(layout, values, chosen=None):
    path = [0]
    for index, variable in enumerate(layout["row_order"]):
        row = layout["rows"][variable]
        direction = values[variable]
        traversal = row if direction else row[::-1]
        detours = {}
        for slot, (clause_index, positive) in enumerate(layout["occurrences"][variable]):
            if direction == positive and (chosen is None or chosen[clause_index] == (variable, slot)):
                a, b = row[3*slot+1:3*slot+3]
                if not direction:
                    a, b = b, a
                detours[a, b] = layout["clause_vertices"][clause_index]
        path.append(traversal[0])
        for a, b in zip(traversal, traversal[1:]):
            if (a, b) in detours:
                path.append(detours[a, b])
            path.append(b)
        if index < len(layout["connectors"]):
            path.append(layout["connectors"][index])
    path.append(layout["terminal"])
    return tuple(path)


def _logical_cycle(cycle, layout):
    if not layout.get("undirected_triples"):
        return tuple(cycle)
    forward = cycle if cycle[1] == 1 else (cycle[0],) + cycle[:0:-1]
    logical = []
    for i in range(0, len(forward), 3):
        u = forward[i] // 3
        if tuple(forward[i:i+3]) != (3*u, 3*u+1, 3*u+2):
            raise AssertionError("forced triple traversal invariant failed")
        logical.append(u)
    return tuple(logical)


def _encode_ports(target, layout, values, chosen=None):
    result = _port_path(layout, values, chosen)
    if layout.get("undirected_triples"):
        result = canonical_cycle(tuple(v for u in result for v in (3*u, 3*u+1, 3*u+2)), directed=False)
    if not target.accepts(result):
        raise AssertionError("port encoder invariant failed")
    return result


def _cnf_to_cycle_decision(problem, source_id, *, undirected=False):
    n, m, literals = problem.nvars, len(problem.clauses), sum(map(len, problem.clauses))
    target, layout = _port_graph(list(range(1, n + 1)), problem.clauses, mandatory=False, undirected=undirected)
    predicted = GraphSize(3*n + 3*literals + m + 1, 6*n + 8*literals + 1) if n else GraphSize(2, 2)
    if undirected:
        predicted = GraphSize(3*predicted.vertices, 2*predicted.vertices+predicted.edges)

    def decode(cycle):
        if not target.accepts(cycle):
            raise ValueError("invalid target cycle")
        position = {v: i for i, v in enumerate(_logical_cycle(cycle, layout))}
        bits = tuple(position[layout["rows"][v][0]] < position[layout["rows"][v][-1]]
                     for v in range(1, n + 1))
        if not problem.accepts(bits):
            raise AssertionError("decision gadget decoding failed")
        return bits

    return Reduction("H06D" if undirected else "H03D", source_id,
                     "undirected-hamiltonian-cycle" if undirected else "directed-hamiltonian-cycle", problem, target,
                     "decision_only", predicted, decode, None, layout)


def undirected_to_directed_bijective(graph: Graph) -> Reduction:
    """Select exactly one unordered incident pair, fixing its traversal orientation.

    A private guarded-port gadget consumes every unselected entry/exit port.
    The selected pair leaves exactly two ports for the source spanning path.
    No SAT encoding, public reduction composition, or solver is called.
    """
    if graph.directed:
        raise ValueError("undirected source required")
    n, e = graph.nvertices, len(graph.edges)
    adjacency = graph.adjacency
    anchor = min(range(n), key=lambda u: (len(adjacency[u]), u)) if n else None
    degree = len(adjacency[anchor]) if n else 0
    if n < 3 or degree < 2:
        target = Graph(0, ())
        def invalid(_):
            raise ValueError("source and target have no cycles")
        return Reduction("H07", "undirected-hamiltonian-cycle", "directed-hamiltonian-cycle",
                         graph, target, "bijective", GraphSize(0, 0), invalid, invalid,
                         {"anchor": anchor, "degree": degree, "pairs": ()})

    def orient(cycle):
        index = cycle.index(anchor)
        forward = cycle[index:] + cycle[:index]
        return forward if forward[1] < forward[-1] else (forward[0],) + forward[:0:-1]

    if degree == 2:
        left, right = adjacency[anchor]
        arcs = [(u, v) for u, v in graph.edges if anchor not in (u, v)]
        arcs = [a for u, v in arcs for a in ((u, v), (v, u))]
        arcs.extend(((anchor, left), (right, anchor)))
        target = Graph(n, tuple(arcs))
        def encode(cycle):
            if not graph.accepts(cycle):
                raise ValueError("invalid source cycle")
            return canonical_cycle(orient(tuple(cycle)))
        def decode(cycle):
            if not target.accepts(cycle):
                raise ValueError("invalid target cycle")
            return canonical_cycle(cycle, directed=False)
        return Reduction("H07", "undirected-hamiltonian-cycle", "directed-hamiltonian-cycle",
                         graph, target, "bijective", GraphSize(n, 2*e-2), decode, encode,
                         {"anchor": anchor, "degree": degree, "pairs": ((left, right),)})

    neighbors = adjacency[anchor]
    pairs = tuple((u, v) for i, u in enumerate(neighbors) for v in neighbors[i+1:])
    p = len(pairs)
    zero = 1
    choices = tuple(range(2, p+2))
    constraints = [(zero, zero, -zero)]
    prefixes = []
    next_var, prefix = p+2, choices[0]
    for choice in choices[1:-1]:
        output = next_var
        next_var += 1
        constraints.append((prefix, choice, -output))
        prefixes.append((prefix, choice, output))
        prefix = output
    constraints.append((prefix, choices[-1], zero))
    base_relations = len(constraints)
    # A false choice consumes its entry and exit vertices inside its row.
    constraints.extend((-choice,) for choice in choices for _ in range(2))
    gadget, layout = _port_graph(list(range(1, next_var)), constraints, mandatory=True)
    entry_ports = layout["clause_vertices"][base_relations::2]
    exit_ports = layout["clause_vertices"][base_relations+1::2]
    external = {u: gadget.nvertices+i for i, u in enumerate(u for u in range(n) if u != anchor)}
    arcs = set(gadget.edges)
    arcs.remove((layout["terminal"], 0))
    for u, v in graph.edges:
        if anchor not in (u, v):
            arcs.update(((external[u], external[v]), (external[v], external[u])))
    for (u, v), enter, leave in zip(pairs, entry_ports, exit_ports):
        arcs.update(((layout["terminal"], enter), (enter, external[u]),
                     (external[v], leave), (leave, 0)))
    target = Graph(gadget.nvertices+n-1, tuple(arcs))
    predicted = GraphSize(n+24*p-3, 2*(e-degree)+51*p-6)

    def encode(cycle):
        if not graph.accepts(cycle):
            raise ValueError("invalid source cycle")
        traversal = orient(tuple(cycle))
        selected = pairs.index((traversal[1], traversal[-1]))
        values = [None, False] + [i == selected for i in range(p)]
        for a, b, output in prefixes:
            values.append(values[a] or values[b])
        path = _port_path(layout, values)
        result = path + (entry_ports[selected],) + tuple(external[u] for u in traversal[1:]) + (exit_ports[selected],)
        if not target.accepts(result):
            raise AssertionError("selector encoder invariant failed")
        return result

    reverse_external = {v: u for u, v in external.items()}
    def decode(cycle):
        if not target.accepts(cycle):
            raise ValueError("invalid target cycle")
        traversal = (anchor,) + tuple(reverse_external[v] for v in cycle if v in reverse_external)
        result = canonical_cycle(traversal, directed=False)
        if not graph.accepts(result) or encode(result) != tuple(cycle):
            raise AssertionError("selector inverse/traversal invariant failed")
        return result

    return Reduction("H07", "undirected-hamiltonian-cycle", "directed-hamiltonian-cycle",
                     graph, target, "bijective", predicted, decode, encode,
                     layout | {"anchor": anchor, "degree": degree, "pairs": pairs,
                               "choices": choices, "prefixes": tuple(prefixes),
                               "entry_ports": entry_ports, "exit_ports": exit_ports,
                               "external": external, "base_relations": base_relations})
