"""Optional local wiring for a trace edge. All indices use model coordinates."""

from np.graphs import Graph
from np.model import CNF
from np.transforms.coloring import OR_EDGES


def _palette(p, graph):
    """Match the emitted OR blocks, including shared negative literal vertices."""
    if any(not c for c in p.clauses):  # The contradiction shortcut emits K4.
        return None
    literals = {i: i + 2 for i in range(1, p.nvars + 1)}
    next_node = 3 + p.nvars
    for i in sorted({-x for c in p.clauses for x in c if x < 0}):
        literals[-i] = next_node
        next_node += 1
    gates = []
    edges = set(graph.edges)
    for ci,row in enumerate(p.clauses):
        left = literals[row[0]]
        for x in row[1:]:
            right = literals[x]
            out, *helpers = range(next_node, next_node + 4)
            block = (0, 1, 2, left, right, out, *helpers)
            if any(tuple(sorted((block[i], block[j]))) not in edges for i, j in OR_EDGES):
                raise AssertionError('palette OR block no longer matches constructor')
            gates.append(dict(inputs=[left, right], output=out, helpers=helpers, clause=ci))
            left = out
            next_node += 4
    if next_node != graph.nvertices:
        raise AssertionError('palette layout changed')
    return dict(kind='palette', palette=['false', 'true', 'base'],
                literals=literals, gates=gates, edges=OR_EDGES)


def wiring(reduction):
    p, q = reduction.source, reduction.target
    if reduction.source_id == 'circuit-sat' and isinstance(q, CNF):
        return dict(kind='circuit', inputs=p.ninputs, defined=(reduction.metadata or {}).get('defined'),
                    helpers=q.nvars-p.ninputs if q.nvars else 0)
    if reduction.target_id == 'circuit-sat' and isinstance(p, CNF):
        return dict(kind='circuit', inputs=q.ninputs)
    if not isinstance(p, CNF):
        return None
    if '>clause-choices-' in reduction.id:
        from np.research.subset_choices.routes import clauses
        rows = clauses(p)
        if () not in rows:
            return dict(kind='choices', rows=rows, inputs=p.nvars,
                        first=reduction.counting=='bijective')
    if reduction.target_id == 'subset-sum':
        from np.transforms.numeric import sat_sum_data
        items,target,qbits,base = sat_sum_data(p)
        if (items,target) != (q.items,q.target):
            raise ValueError('Subset sum layout mismatch')
        return dict(kind='digits', base=base, bits=qbits, inputs=p.nvars, clauses=len(p.clauses))
    if reduction.id == 'compact_cut':
        copies = reduction.metadata['copies']
        return dict(kind='square', copies=copies, base=q.graph.nvertices-3*copies,
                    positive=len(q.graph.edges)-5*copies)
    if reduction.id in ('R02P', 'R02D'):
        return dict(kind='prefix', shared_variables=p.nvars,
                    helpers=list(range(p.nvars + 1, q.nvars + 1)))
    if reduction.target_id.removeprefix('normalized-') in ('3-coloring', 'graph-coloring'):
        return _palette(p, q.graph)
    layout = reduction.metadata or {}
    if layout.get('strategy') in ('rings', 'constant'):
        return dict(kind=layout['strategy'], sizes=layout.get('sizes'), variables=layout.get('variables'))
    q = getattr(q, 'graph', q)
    if isinstance(q, Graph) and 'rows' in layout:
        stride = 3 if layout.get('undirected_triples') else 1
        rows = {i: [stride * v + offset for v in row for offset in range(stride)]
                for i, row in layout['rows'].items() if 1 <= i <= p.nvars}
        if any(v < 0 or v >= q.nvertices for row in rows.values() for v in row):
            raise AssertionError('Hamiltonian row outside target graph')
        if rows:
            # Describe the entire traversal in logical coordinates, including
            # auxiliary rows. A forced in/middle/out triple has one logical ID.
            strategy = layout.get('strategy', 'pinned' if reduction.counting == 'bijective' else 'optional')
            return dict(kind='rows', strategy=strategy, rows=rows, stride=stride, inputs=p.nvars,
                        spans=[(i, row[0], row[-1]) for i, row in layout['rows'].items()],
                        clauses=layout['clause_vertices'],occurrences=layout['occurrences'])
    return None


def record_wiring(ports, index, key, links):
    """Transport a directed row layout through the registered triple split."""
    previous = ports.get(index - 1)
    if key == 'H02' and previous and previous['kind'] == 'rows':
        rows = {x: [3*v + j for v in row for j in range(3)]
                for x, row in previous['rows'].items()}
        links = dict(previous, stride=3, rows=rows)
    if key in ('K25-dhc-dhp', 'K25-dhc-st') and previous and previous['kind'] == 'rows':
        links = previous
    if links:
        ports[index] = links
