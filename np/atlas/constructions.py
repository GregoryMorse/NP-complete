"""Additional atlas constructions. Keep their evidence separate from audited route IDs."""

from np.registry import build_reduction
from np.research.hamiltonian_ports.components import DHC, DHP, component_tables, sat_tour, tour_size


def _direct():
    for src in ('sat', '3sat'):
        for dst, short in ((DHC, 'dhc'), (DHP, 'dhp')):
            for kind in ('rings', 'port'):
                key = f'AT-{kind}-{src}-{short}'
                yield key, dict(id=key, source=src, target=dst, counting='bijective', status='tested',
                                function='sat_tour', components=kind == 'rings')


EXTRA = dict(_direct())


def alternatives():
    yield from EXTRA.values()
    for src in ('sat', '3sat'):
        for suffix, dst in (('H02', 'undirected-hamiltonian-cycle'),
                            ('K25-dhc-st', 'st-directed-hamiltonian-path'),
                            ('K25-dhc-uhp', 'undirected-hamiltonian-path')):
            first = f'AT-rings-{src}-dhc'
            yield dict(id=first+'-'+suffix, source=src, target=dst, counting='bijective',
                       status='tested', steps=[first, suffix])


def formula(entry):
    cycle = entry['target'] == DHC
    spec = {}
    if entry['components']:
        spec['Independent components of at most three variables each'] = dict(
            q='q_i satisfying assignments of component i. Use [1] for no variables and no clauses.',
            vertices='sum(q_i)' + (' + 1' if cycle else ''),
            arcs='sum(q_i where q_i > 1) + sum(q_i * q_(i+1))' + (' + q_first + q_last' if cycle else ''),
            count='product(q_i), one start per local model. A zero factor uses the contradiction below.')
    spec['Compact exact-one rows'] = dict(
        g='sum(max(0, width - 2))', t='number of clauses of width >= 2',
        r='n + 4g + t', T='m + 3g', vertices='3r + 10T + 1',
        arcs='6r + 21T' + (' + 1' if cycle else ''), count='One tour per assignment')
    spec['Constants (vertices, arcs)'] = dict(contradiction=[0, 0] if cycle else [2, 0],
                                             empty_true=[2, 2] if cycle else [1, 0])
    return spec


def predict_tour(entry, p):
    tables = component_tables(p) if entry['components'] else None
    size = tour_size(p, tables, entry['target'] == DHC)
    return dict(n_v=size.vertices, m_a=size.edges)


def make_step(key, p):
    entry = EXTRA.get(key)
    if entry is None:
        return build_reduction(key, p)
    return sat_tour(p, source_id=entry['source'], target_id=entry['target'],
                    components=entry['components'])
