"""Compose the normalized coloring frontends with exact and raw suffixes."""

from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.research import ranked_counted_routes as counted
from np.research.clique_partitions.partition_cnf_routes import declaration_primitives
from np.routing import approved_count_fallback, approved_fallback

from . import raw_coloring_routes as raw


NAMESPACE = 'NormalizedColorRoutes'
IMPORTS = (*raw.prior.IMPORTS, 'SatCliquePartitions', 'NormalizedRouteProbes')
GENERAL, THREE = 'normalized-graph-coloring', 'normalized-3-coloring'
STEPS = {
    f'K25-verifier-{source}-3sat': (
        source, '3sat', 'domain_to_cnf', {'source_id': source, 'width_three': True},
        'NormalizedColorCNF.' + compiler,
    ) for source, compiler in ((GENERAL, 'three'), (THREE, 'fixedWidthThree'))
}
SOURCES = {GENERAL: 'CliquePartitionWords.colorProblem', THREE: 'NormalizedColorCNF.fixedThree'}
NODES = raw.prior.NODES | counted.DESTINATION_NODES
PROBES = ('NPFormal.NormalizedRouteProbes.countAndDivide', 'NPFormal.NormalizedRouteProbes.fixedView',
          'NPFormal.NormalizedRouteProbes.replay')


def selected(data, catalogue):
    rows = [r for r in catalogue['routes'] if r['source'] in SOURCES]
    for row in rows:
        assert row['steps'][0] in STEPS, row['id']
        approve = approved_fallback if row['counting'] == 'bijective' else approved_count_fallback
        assert approve(row, data), row['id']
    return rows


def fixtures(source, small):
    # K4 is rejected before the first gate. The empty graph has one empty
    # coloring. Two isolated vertices give the distinct words 00 and 01.
    cases = [raw.make(0, (), 3, source), raw.make(4, raw.complete(4), 3, source)]
    if not small:
        cases.append(raw.make(2, (), 3, source))
    return cases


def view(source, small):
    name, render = ('PartitionProbes.colorView', raw.lean_instance) if source == GENERAL else (
        'NormalizedRouteProbes.fixedView', raw.lean_graph)
    return name + ' [' + ','.join(render(p) for p in fixtures(source, small)) + ']'


def factors(row):
    return [row['count_factor'] if s in counted.RAW_SUFFIXES else 1 for s in row['steps']]


def declaration(row, known, registered):
    """Use the tagged step at its actual position, even before an exact suffix."""
    source, target = SOURCES[row['source']], NODES[row['target']]
    tagged = set(row['steps']) & counted.RAW_SUFFIXES.keys()
    exact = row['counting'] == 'bijective'
    assert len(tagged) == (0 if exact else 1)
    factor = 1 if exact else row['count_factor']
    if exact:
        # The source type for fixed-three colors uses symmetric graphs.
        # The normalized target is the palette compiler's listed graph.
        name, body = exact_declaration(row, NODES | {row['source']: source},
                                       declaration_primitives(row, known))
    else:
        assert row['counting'] == 'constant_factor' and factor > 1
        name = 'r_' + row['id'].replace('-', '_')
        path = '.identity _'
        for step in reversed(row['steps']):
            if step in tagged:
                src, dst, fn, options, term = counted.RAW_SUFFIXES[step]
                entry = registered[step]
                assert (entry['source'], entry['target'], entry['function'], entry['options']) == (src, dst, fn, options)
                assert entry['counting'] == 'constant_factor' and entry['count_factor'] == factor
            else:
                term = f'({known[step][4]}).toUniform'
            path = f'.cons {term} ({path})'
        body = [
            f'def {name} : Route {source} {target} := {path}',
            f'theorem {name}_factor (p : ({source}).Instance) : (factorTrace {name} p).prod={factor} := rfl',
            f'def {name}_witnesses (p : ({source}).Instance) :',
            f'    WitnessEquiv (Solutions {target} (evaluate {name} p)) (Solutions {source} p × Fin {factor}) :=',
            f'  (witnessed {name} p).trans ((WitnessEquiv.refl _).product (WitnessEquiv.finCast ({name}_factor p)))',
        ]
    body.extend((
        f'theorem {name}_counts (p : ({source}).Instance)',
        f'    [BEq (Solutions {source} p)] [LawfulBEq (Solutions {source} p)]',
        f'    (src : Enumeration (Solutions {source} p))',
        f'    (dst : Enumeration (Solutions {target} (evaluate {name} p))) :',
        f'    dst.values.length=src.values.length*{factor} ∧ dst.values.length/{factor}=src.values.length :=',
        f'  NormalizedRouteProbes.countAndDivide {name} p {factor} ({name}_factor p) src dst', '',
    ))
    return name, body


def generate(data, catalogue):
    rows = selected(data, catalogue)
    known = raw.primitives(data) | STEPS
    validate_primitives(data, {s: known[s] for r in rows for s in r['steps'] if s not in counted.RAW_SUFFIXES})
    registered = {p['id']: p for p in data['implementations']}
    lines = [*('import ' + i for i in dict.fromkeys(IMPORTS)), 'set_option autoImplicit false',
             'set_option warningAsError true', f'namespace NPFormal.{NAMESPACE}',
             'open ReductionRoute TypedGraphRoutes NumericRoutes', '']
    calls, names, ids, views = [], [], [], {}
    for row in rows:
        name, body = declaration(row, known, registered)
        lines.extend(body)
        names.append(name)
        ids.append(row['id'])
        key = row['source'], raw.large_layout(row)
        alias = views.setdefault(key, f'cases{len(views)}')
        calls.append(f'  NormalizedRouteProbes.replay "{row["id"]}" {name} {alias}')
    assert len(names) == len(set(names))
    lines.extend((f'end NPFormal.{NAMESPACE}', ''))
    prelude = [f'import {NAMESPACE}', f'open NPFormal NPFormal.{NAMESPACE}',
               *(f'def {alias} := {view(*key)}' for key, alias in views.items())]
    return '\n'.join(lines), ('\n'.join(prelude), calls), names, ids


def theorems(names):
    return [f'NPFormal.{NAMESPACE}.{name}{tail}' for name in names
            for tail in ('', '_factor', '_witnesses', '_counts')]
