"""Composed exact routes whose last step is the numbered SAT-to-cycle compiler."""

from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.research.pseudo_boolean import sat_ilp_routes as prior
from np.research.set_matching import registered_routes as matching
from np.routing import approved_fallback


NAMESPACE = 'RegisteredSatPorts'
WITNESS_VERTEX_CAP = 100
IMPORTS = (*prior.IMPORTS,'SatPorts')
PROBE_IMPORTS = (*prior.PROBE_IMPORTS,'SatPortRouteProbes')
STEPS = {
    f'{id}-{source}': (source,target,function,{'source_id':source,'parsimonious':True},f'SatPorts.{proof} {directed}')
    for id,target,function,directed in (
        ('H03','directed-hamiltonian-cycle','cnf_to_directed_cycle','true'),
        ('H06','undirected-hamiltonian-cycle','cnf_to_undirected_cycle','false'),
    )
    for source,proof in (('sat','exact'),('3sat','exactThree'))
}


def primitives(data):
    return prior.primitives(data) | STEPS


def selected(data, catalogue):
    known = primitives(data)
    return [r for r in catalogue['routes'] if r['counting'] == 'bijective' and r['steps'][-1] in STEPS
            and all(step in known for step in r['steps'])]


def generate(data, catalogue):
    known = primitives(data)
    validate_primitives(data,known)
    lines = [*('import ' + i for i in IMPORTS),'set_option autoImplicit false','set_option warningAsError true',
             f'namespace NPFormal.{NAMESPACE}','open ReductionRoute TypedGraphRoutes NumericRoutes','']
    names,ids,calls = [],[],[]
    for row in selected(data,catalogue):
        assert approved_fallback(row,data)
        name,body = exact_declaration(row,prior.NODES,known)
        lines.extend(body)
        names.append(name)
        ids.append(row['id'])
        cnf = known[row['steps'][-1]][0]
        prefix = '.identity _'
        for step in reversed(row['steps'][:-1]):
            prefix = f'.cons ({known[step][4]}).toUniform ({prefix})'
        lines.extend((f'def {name}_prefix : Route {prior.NODES[row["source"]]} {prior.NODES[cnf]} :=',
                      f'  {prefix}',''))
        as_cnf = 'id' if cnf == 'sat' else 'Subtype.val'
        calls.append(f'  SatPortRouteProbes.probes "{row["id"]}" {WITNESS_VERTEX_CAP} {name} {name}_factor {name}_prefix '
                     f'{as_cnf} {prior.view(row["source"],True)}')
    lines.extend((f'end NPFormal.{NAMESPACE}',''))
    prelude = [f'import {NAMESPACE}',*('import ' + i for i in PROBE_IMPORTS),
               'open NPFormal NPFormal.CSPRouteProbes',f'open NPFormal.{NAMESPACE}',matching.fixture_definitions()]
    return '\n'.join(lines), ('\n'.join(prelude),calls), names, ids
