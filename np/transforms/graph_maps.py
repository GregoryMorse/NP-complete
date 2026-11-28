"""Exact typed-DAG and compact factorial graph-map constructions."""

from itertools import combinations
from math import factorial, prod
from np.graphs import Graph
from np.classic import _reduction
from np.reductions import Reduction
from np.encodings.graph_anchors import ordered_attachments
from np.families.color_lists import ListColoring3, Precoloring3, color_lists, csp_view
from np.families.graph_maps import GraphMapping, relation_tags, support_rows
from np.families.csp import FiniteCSP
from .coloring import palette_construction


def sat_to_precoloring(p, *, source_id="sat"):
    graph, encode, decode = palette_construction(p)
    edges = tuple((a, b) for a, b in graph.edges if not (a < 3 and b < 3))
    used = {v for edge in edges for v in edge}
    kept = tuple(v for v in range(graph.nvertices) if v >= 3 or v in used)
    renaming = {v: i for i, v in enumerate(kept)}
    target = Precoloring3(
        Graph(len(kept), tuple((renaming[a], renaming[b]) for a, b in edges), False),
        tuple((renaming[v], v) for v in range(3) if v in renaming),
    )

    def forward(w):
        original = encode(w)
        return tuple(original[v] for v in kept)

    def backward(w):
        original = list(range(3)) + [None] * (graph.nvertices - 3)
        for v, a in zip(kept, w):
            original[v] = a
        return decode(tuple(original))

    return _reduction(
        "sat_to_precoloring",
        p,
        target,
        source_id,
        "precoloring-extension-3",
        forward,
        backward,
        source_id=source_id,
    )


def precoloring_to_lists(p):
    target = ListColoring3(p.graph, color_lists(p))
    return _reduction(
        "precoloring_to_lists",
        p,
        target,
        "precoloring-extension-3",
        "list-3-coloring",
        tuple,
        tuple,
    )


def lists_to_precoloring(p):
    if any(not row for row in p.lists):
        target = Precoloring3(Graph(2, ((0, 1),), False), ((0, 0), (1, 0)))
        return _reduction(
            "lists_to_precoloring",
            p,
            target,
            "list-3-coloring",
            "precoloring-extension-3",
            lambda w: (),
            lambda w: (),
        )
    n = p.graph.nvertices
    fixed = tuple((v, row[0]) for v, row in enumerate(p.lists) if len(row) == 1)
    anchors = {}
    for v, c in fixed:
        anchors.setdefault(c, v)
    missing = sorted(
        {c for row in p.lists if len(row) == 2 for c in range(3) if c not in row}
    )
    fresh = []
    for c in missing:
        if c not in anchors:
            anchors[c] = n + len(fresh)
            fresh.append(c)
    edges = list(p.graph.edges)
    edges.extend(
        (v, anchors[c])
        for v, row in enumerate(p.lists)
        if len(row) == 2
        for c in range(3)
        if c not in row
    )
    target = Precoloring3(
        Graph(n + len(fresh), tuple(edges), False),
        fixed + tuple((n + j, c) for j, c in enumerate(fresh)),
    )
    return _reduction(
        "lists_to_precoloring",
        p,
        target,
        "list-3-coloring",
        "precoloring-extension-3",
        lambda w: w + tuple(fresh),
        lambda w: w[:n],
    )


def lists_to_csp(p, *, source_id="list-3-coloring"):
    return _reduction(
        "lists_to_csp",
        p,
        csp_view(p),
        source_id,
        "binary-csp",
        tuple,
        tuple,
        source_id=source_id,
    )


def _blocks(p):
    """Candidate entries (original index, value); each constraint row has its own block."""
    blocks = [tuple((v, a) for a in domain) for v, domain in enumerate(p.domains)]
    blocks += [tuple((j, row) for row in rows) for j, (_, rows) in enumerate(p.tables)]
    return tuple(blocks)


def _locally_false(p):
    return any(not d for d in p.domains) or any(not rows for _, rows in p.tables)


def _active_view(p):
    return FiniteCSP(
        p.domains,
        tuple(
            (scope, rows)
            for scope, rows in p.tables
            if len(rows) != prod(len(p.domains[v]) for v in scope)
        ),
        p.kind,
    )


def typed_data(p, attachments=ordered_attachments):
    n = len(p.domains)
    s = n + len(p.tables)
    if not s:
        return Graph(0, (), True), Graph(0, (), True), (), ()
    if s == 1:
        block = tuple(range(len(_blocks(p)[0])))
        return Graph(1, (), True), Graph(len(block), (), True), (block,), ()
    anchor, pairs = attachments(n, len(p.tables))
    spine = [(i, i + 1) for i in range(anchor - 1)]
    pattern_edges = list(spine)
    host_edges = list(spine)
    host_blocks = []
    cursor = anchor
    for i, (block, (start, finish)) in enumerate(zip(_blocks(p), pairs, strict=True)):
        indices = tuple(range(cursor, cursor + len(block)))
        cursor += len(block)
        host_blocks.append(indices)
        pattern_edges.extend(((start, anchor + i), (anchor + i, finish)))
        for v in indices:
            host_edges.extend(((start, v), (v, finish)))
    for j, (scope, rows) in enumerate(p.tables):
        for coordinate, v in enumerate(scope):
            pattern_edges.append((anchor + v, anchor + n + j))
            for row_index, row in enumerate(rows):
                a = p.domains[v].index(row[coordinate])
                host_edges.append((host_blocks[v][a], host_blocks[n + j][row_index]))
    return (
        Graph(anchor + s, tuple(pattern_edges), True),
        Graph(cursor, tuple(host_edges), True),
        tuple(host_blocks),
        tuple(range(anchor)),
    )


def _assignment_entries(p, w):
    return tuple(p.domains[v].index(a) for v, a in enumerate(w)) + tuple(
        rows.index(tuple(w[v] for v in scope)) for scope, rows in p.tables
    )


def csp_to_typed_map(p, *, target_id="graph-homomorphism", source_id="finite-csp"):
    if _locally_false(p):
        target = GraphMapping(Graph(1, (), True), Graph(0, (), True), target_id)
        return _reduction(
            "csp_to_typed_map",
            p,
            target,
            source_id,
            target_id,
            lambda w: (),
            lambda w: (),
            source_id=source_id,
            target_id=target_id,
        )
    core = _active_view(p)
    pattern, host, blocks, anchors = typed_data(core)
    target = GraphMapping(pattern, host, target_id)

    def encode(w):
        return anchors + tuple(
            block[a] for block, a in zip(blocks, _assignment_entries(core, w))
        )

    def decode(w):
        offset = len(anchors)
        return tuple(
            p.domains[v][blocks[v].index(w[offset + v])] for v in range(len(p.domains))
        )

    return _reduction(
        "csp_to_typed_map",
        p,
        target,
        source_id,
        target_id,
        encode,
        decode,
        source_id=source_id,
        target_id=target_id,
    )


def compact_data(p):
    n = len(p.domains)
    s = n + len(p.tables)
    blocks = []
    labels = []
    cursor = 0
    for i, block in enumerate(_blocks(p)):
        indices = tuple(range(cursor, cursor + len(block)))
        cursor += len(block)
        blocks.append(indices)
        labels.extend((i, j) for j in range(len(block)))
    edges = []
    for i, j in combinations(range(s), 2):
        if i < n <= j and i in p.tables[j - n][0]:
            coordinate = p.tables[j - n][0].index(i)
            for a, value in zip(blocks[i], p.domains[i]):
                edges.extend(
                    (a, b)
                    for b, row in zip(blocks[j], p.tables[j - n][1])
                    if value == row[coordinate]
                )
        else:
            edges.extend((a, b) for a in blocks[i] for b in blocks[j])
    return (
        Graph(s, tuple(combinations(range(s), 2)), False),
        Graph(cursor, tuple(edges), False),
        tuple(blocks),
        tuple(labels),
    )


def csp_to_compact_map(p, *, target_id="graph-homomorphism", source_id="finite-csp"):
    from np.lab import relation_ids

    if source_id not in relation_ids(p):
        raise ValueError("source ID does not match CSP witness relation")
    core = _active_view(p)
    if _locally_false(p):
        pattern, host, blocks, labels = Graph(1, (), False), Graph(0, (), False), (), ()
    else:
        pattern, host, blocks, labels = compact_data(core)
    target = GraphMapping(pattern, host, target_id)
    factor = factorial(pattern.nvertices)

    def encode(w):
        if not p.accepts(w):
            raise ValueError("invalid source witness")
        return tuple(block[a] for block, a in zip(blocks, _assignment_entries(core, w)))

    def decode(w):
        if not target.accepts(w):
            raise ValueError("invalid target witness")
        entries = {labels[a][0]: labels[a][1] for a in w}
        result = tuple(p.domains[v][entries[v]] for v in range(len(p.domains)))
        if not p.accepts(result):
            raise AssertionError("decoded assignment violates a source table")
        return result

    entry = dict(
        id="csp_to_compact_map",
        source=source_id,
        target=target_id,
        function="csp_to_compact_map",
        options=dict(source_id=source_id, target_id=target_id),
        counting="constant_factor",
        count_factor_kind="factorial_clique_order",
        count_factor_formula="factorial(k_clique)",
    )
    from np.formulas import predict_parameters

    if target.parameters != predict_parameters(entry, p):
        raise AssertionError("compact graph size map failed")
    return Reduction(
        "csp_to_compact_map",
        source_id,
        target_id,
        p,
        target,
        "constant_factor",
        target.size,
        decode,
        encode,
        dict(
            classic_entry=entry,
            count_factor=factor,
            fiber_law="one vertex from every active block, in all k_clique! pattern orders",
            count_factor_formula="factorial(k_clique)",
        ),
    )


def graph_map_to_csp(p):
    h = p.host.nvertices
    relations = {}
    tables = []
    for i, j, tag in relation_tags(p):
        if tag not in relations:
            supports = support_rows(p, tag)
            relations[tag] = tuple(
                (a, b)
                for a, mask in enumerate(supports)
                for b in range(h)
                if mask & (1 << b)
            )
        tables.append(((i, j), relations[tag]))
    target = FiniteCSP(
        (tuple(range(h)),) * p.pattern.nvertices, tuple(tables), "binary-csp"
    )
    return _reduction("graph_map_to_csp", p, target, p.kind, "binary-csp", tuple, tuple)


def graph_map_to_cnf(
    p, *, width_three=False, domain_encoding="direct", relation_encoding="forbidden"
):
    if isinstance(relation_encoding, dict):
        relation_encoding = dict(relation_encoding)
    from np.encodings.graph_map_cnf import plan
    from np.circuits import CircuitCNF

    c, encode, decode = plan(
        p,
        CircuitCNF,
        width_three=width_three,
        domain_encoding=domain_encoding,
        relation_encoding=relation_encoding,
    )
    return _reduction(
        "graph_map_to_cnf",
        p,
        c.finish(),
        p.kind,
        "3sat" if width_three else "sat",
        lambda w: c.evaluate(encode(w)),
        decode,
        width_three=width_three,
        domain_encoding=domain_encoding,
        relation_encoding=relation_encoding,
    )


def csp_graph_map_choices(p, *, target_id="graph-homomorphism", source_id="finite-csp"):
    """Keep the exact map, plus a smaller uniform-factor instance when useful."""
    exact = csp_to_typed_map(p, target_id=target_id, source_id=source_id)
    compact = csp_to_compact_map(p, target_id=target_id, source_id=source_id)
    e, c = exact.target.parameters, compact.target.parameters
    smaller = c["n_G"] + c["n_H"] < e["n_G"] + e["n_H"]
    return (exact, compact) if smaller else (exact,)


def graph_map_cnf_frontier(p, *, width_three=False):
    """Instance-specific nondominated outputs, retaining equal-size alternatives."""
    variants = []
    for domain in ("direct", "compact", "binary"):
        for relation in ("forbidden", "supports"):
            r = graph_map_to_cnf(
                p,
                width_three=width_three,
                domain_encoding=domain,
                relation_encoding=relation,
            )
            if any(old.target == r.target for old in variants):
                continue
            variants.append(r)

    def costs(r):
        q = r.target.parameters
        return tuple(q[k] for k in ("n", "m", "L", "k"))

    return tuple(
        r
        for r in variants
        if not any(
            all(a <= b for a, b in zip(costs(other), costs(r)))
            and costs(other) != costs(r)
            for other in variants
        )
    )
