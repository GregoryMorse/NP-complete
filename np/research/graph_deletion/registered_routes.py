"""Extend the audited hub paths with all registered deletion CNF compilers."""

import re

from np.families.deletions import GraphDeletion
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.graphs import Graph
from np.research.exact_one_reverse import positive_routes as exact_one
from np.research.nae_reverse import positive_routes as positive_nae
from np.research.nae_reverse.routes import RAW
from np.research.triples.routes import KINDS as TRIPLES, NODES as BASE_NODES
from np.routing import approved_count_fallback, approved_fallback

from .typed_routes import TARGETS


NAMESPACE = 'RegisteredDeletionCompilerRoutes'
KINDS = {
    'feedback-vertex-set': 'forest',
    'directed-feedback-vertex-set': 'directedVertex',
    'directed-feedback-arc-set': 'directedArc',
    'odd-cycle-transversal': 'odd',
}
DIRECTED_VERTEX = 'directed-feedback-vertex-set'
DFVS = 'GD02-' + DIRECTED_VERTEX
IMPORTS = tuple(dict.fromkeys((*positive_nae.IMPORTS, *exact_one.IMPORTS,
                               'DeletionRegisteredCompiler', 'DeletionReciprocalCompiler')))
PROBE_IMPORTS = (*positive_nae.PROBE_IMPORTS, 'DeletionRegisteredProbes')
RECIPROCAL = {DFVS: ('3sat', DIRECTED_VERTEX, 'threecnf_to_deletion', {'target_id': DIRECTED_VERTEX},
                     'DeletionReciprocalCompiler.reduction')}


def raw_node(domain):
    return f'(DeletionRegisteredCompiler.problem .{KINDS[domain]})'


NODES = BASE_NODES | {DIRECTED_VERTEX: raw_node(DIRECTED_VERTEX)}


def declarations(data):
    """Resolve recipe variants from their own IDs and option values."""
    entries = [e for e in data['implementations'] if e['id'].startswith('GD03-')]
    steps = {}
    for entry in entries:
        source, target = entry['source'], entry['target']
        options = entry['options']
        budget, graph = options['cardinality_encoding'], options['graph_encoding']
        assert graph in ('auto', 'cycles', 'reachability') and budget in ('auto', 'binary', 'unary', 'direct')
        assert options['width_three'] == (target == '3sat')
        word = str(options['width_three']).lower()
        proof = f'(DeletionRegisteredCompiler.reduction .{KINDS[source]} .{budget} .{graph} {word})'
        steps[entry['id']] = (source, target, 'deletion_to_cnf', options, proof)
    return steps


def tables(data):
    return positive_nae.PRIMITIVES | exact_one.PRIMITIVES | declarations(data) | RECIPROCAL


def selected(data, catalogue):
    known = tables(data).keys()
    return [r for r in catalogue['routes'] if r['counting'] == 'bijective'
            and (r['steps'][0].startswith('GD03-') or DFVS in r['steps']) and set(r['steps']) <= known]


def selected_counted(data, catalogue):
    known = tables(data).keys() | RAW.keys()
    return [r for r in catalogue['routes'] if r['counting'] == 'constant_factor'
            and r['steps'][0].startswith('GD03-') and set(r['steps']) <= known]


def graph_samples(domain, direct=False, counted=False):
    signed = domain.startswith('directed-')
    cycle = ((0, 1), (1, 2), (2, 0) if signed else (0, 2))
    result = [GraphDeletion(Graph(0, (), signed), -1, domain),
              GraphDeletion(Graph(3, cycle, signed), 1, domain)]
    if direct or counted:
        result.append(GraphDeletion(Graph(0, (), signed), 0, domain))
    if direct:
        result.extend((GraphDeletion(Graph(3, cycle, signed), 0, domain),
                       GraphDeletion(Graph(2, (), signed), 1, domain)))
        if signed:
            result.append(GraphDeletion(Graph(2, ((0, 1), (1, 0)), True), 1, domain))
    return result


def lean_instance(sample):
    edges = '[' + ','.join(f'({a},{b})' for a,b in sample.graph.edges) + ']'
    return (f'DeletionRegisteredCompiler.ofLists .{KINDS[sample.kind]} {sample.graph.nvertices} '
            f'{edges} ({sample.threshold}) (by decide) (by decide) (by decide)')


def view_source(domain, direct=False, counted=False):
    kind = KINDS[domain]
    literals = ','.join(map(lean_instance, graph_samples(domain, direct, counted)))
    return f'(DeletionRegisteredProbes.view .{kind} [{literals}])'


def view_target(domain):
    if domain == DIRECTED_VERTEX:
        return '(DeletionRegisteredProbes.view .directedVertex [])'
    if domain in TRIPLES:
        return f'(TripleProbes.view .{TRIPLES[domain]} false)'
    return positive_nae.view(domain, False)


def generate(data, catalogue):
    primitives = tables(data)
    validate_primitives(data, primitives)
    module = [*('import ' + name for name in IMPORTS), 'set_option autoImplicit false',
              'set_option warningAsError true', f'namespace NPFormal.{NAMESPACE}',
              'open ReductionRoute NumericRoutes TypedGraphRoutes', '']
    names, ids = [], []
    normal, graph, counted = [], [], []
    for r in selected(data, catalogue):
        assert approved_fallback(r, data), r['id']
        source, target = r['source'], r['target']
        nodes = NODES | ({source: raw_node(source)} if source in KINDS else {})
        name, code = exact_declaration(r, nodes, primitives)
        names.append(name)
        ids.append(r['id'])
        module.extend(code)
        src = view_source(source) if source in KINDS else positive_nae.view(source, True)
        call = 'coverageProbe' if target in TARGETS else 'probes'
        (graph if target in TARGETS else normal).append(
            f'  {call} "{r["id"]}" {name} {name}_factor {src} {view_target(target)}')
    for r in selected_counted(data, catalogue):
        assert approved_count_fallback(r, data) and r['count_factor'] == 2
        assert re.fullmatch(r'[A-Za-z0-9_-]+',r['id'])
        name = 'r_' + re.sub(r'[^A-Za-z0-9]', '_', r['id'])
        source, target = raw_node(r['source']), NODES[r['target']]
        path = '.identity _'
        for step in reversed(r['steps']):
            constructor = RAW[step][4] if step in RAW else f'({primitives[step][4]}).toUniform'
            path = f'.cons {constructor} ({path})'
        module.extend((
            f'def {name} : Route {source} {target} := {path}',
            f'theorem {name}_factor (input : ({source}).Instance) : (factorTrace {name} input).prod = 2 := rfl',
            f'def {name}_witnesses (input : ({source}).Instance) :',
            f'    WitnessEquiv (Solutions {target} (evaluate {name} input)) (Solutions {source} input × Fin 2) :=',
            f'  (witnessed {name} input).trans ((WitnessEquiv.refl _).product (WitnessEquiv.finCast ({name}_factor input)))',
            '',
        ))
        names.append(name)
        counted.append(f'  UniformNaeProbes.probes "{r["id"]}" {name} '
                       f'{view_source(r["source"], counted=True)} {view_target(r["target"])}')
    direct = [f'  SetCoverProbes.primitive "{key}" {proof} {view_source(source,True)} {view_target(target)}'
              for key,(source,target,_,_,proof) in declarations(data).items()]
    direct.append(f'  SetCoverProbes.primitive "{DFVS}" DeletionReciprocalCompiler.reduction '
                  f'DominationProbes.directThree {view_target(DIRECTED_VERTEX)}')
    module.extend((f'end NPFormal.{NAMESPACE}', ''))
    return '\n'.join(module), (normal, graph, counted, direct), names, ids
