"""Additional atlas constructions. Keep their evidence separate from audited route IDs."""

from dataclasses import replace

from np.registry import build_reduction, registry
from np.research.atlas.terminal import terminal, core
from np.research.circuits.asserted import asserted_cnf
from np.research.hamiltonian_ports.components import DHC, DHP, component_tables, sat_tour, tour_size


def _direct():
    for dst in ('sat', '3sat'):
        key = 'AT-assert-' + dst
        yield key, dict(id=key, source='circuit-sat', target=dst, counting='bijective',
                        status='tested', function='asserted_cnf')
    for src in ('sat', '3sat'):
        for dst, short in ((DHC, 'dhc'), (DHP, 'dhp')):
            for kind in ('rings', 'port'):
                key = f'AT-{kind}-{src}-{short}'
                yield key, dict(id=key, source=src, target=dst, counting='bijective', status='tested',
                                function='sat_tour', components=kind == 'rings')


EXTRA = dict(_direct())
BASE = {r['id']: r for r in registry()['implementations']}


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
    if entry['function'] == 'asserted_cnf':
        return dict(n='Primary inputs + the number of binary OR, XOR and wide-OR definitions',
                    m='3 per binary OR, 4 per XOR, d+1 per wide OR of arity d, plus asserted clauses',
                    L='7 per binary OR, 12 per XOR, 3d+1 per wide OR, plus widths of asserted clauses',
                    splitting='In 3SAT, width d > 3 adds d-3 binary OR definitions and leaves a ternary clause.',
                    final='Retain distinct inclusion-minimal clauses after dropping tautologies.',
                    count='Input assignment uniquely determines every auxiliary bit.')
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
    if key.startswith('AT-min-'):
        base = key.removeprefix('AT-min-')
        spec = BASE[base]
        if spec['counting'] != 'bijective':
            raise ValueError('Exact terminal expected')
        return terminal(base, p, spec['source'], spec['target'])
    entry = EXTRA.get(key)
    if entry is None:
        return build_reduction(key, p)
    if entry['function'] == 'asserted_cnf':
        r = asserted_cnf(p, width_three=entry['target'] == '3sat')
        q = core(r.target)
        return replace(r, target=q, predicted_size=q.size)
    return sat_tour(p, source_id=entry['source'], target_id=entry['target'],
                    components=entry['components'])
