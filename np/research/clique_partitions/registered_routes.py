"""Registry-matched routes ending in the exact clique partition compiler."""

from np.families.coloring import Coloring
from np.families.partitions import CliquePartition
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.graphs import Graph
from np.model import CNF
from np.research.circuits.registered_sat_circuit import lean_cnf
from np.research.graph_deletion import registered_routes as deletion
from np.research.hamiltonian_ports import registered_sat_ports as ports
from np.research.set_matching import registered_matching_ilp as prior, registered_routes as matching
from np.routing import approved_fallback


NAMESPACE = 'RegisteredCliquePartitions'
PARTITION = 'vertex-clique-partition'
COLOR = 'normalized-graph-coloring'
THREE = 'normalized-3-coloring'
EDGE_CAP = 96
WORD_CAP = 64
IMPORTS = (*prior.IMPORTS, 'CliquePartitionCosts', 'PartitionDomains')
PROBE_IMPORTS = (*ports.PROBE_IMPORTS, 'PartitionProbes', 'DeletionRegisteredProbes')
NODES = prior.NODES | {PARTITION:'CliquePartitionWords.problem'}
STEPS = {
    f'CP01-{source}-{mode}': (source,PARTITION,'sat_to_clique_partition',
        {'source_id':source,'free_encoding':mode},f'SatCliquePartitions.{proof} {str(mode=="matching").lower()}')
    for source,proof in (('sat','sat'),('3sat','three')) for mode in ('palette','matching')
}
COMPLEMENTS = {
    f'CP02-{COLOR}': (COLOR,PARTITION,'normalized_coloring_to_partition',
                      {'source_id':COLOR},'CliquePartitionWords.fromColoring'),
    f'CP02-{THREE}': (THREE,PARTITION,'normalized_coloring_to_partition',
                      {'source_id':THREE},'SatCliquePartitions.fromThreeColoring'),
    'CP03': (PARTITION,COLOR,'clique_partition_to_coloring',{},'CliquePartitionWords.toColoring'),
}


def selected(data, catalogue):
    known = prior.primitives(data) | STEPS
    return [r for r in catalogue['routes'] if r['counting'] == 'bijective' and
            r['steps'][-1] in STEPS and set(r['steps']) <= known.keys()]


def source_view(row):
    if row['steps'][0].startswith('GD03-'):
        return deletion.view_source(row['source'])
    view = ports.prior.view(row['source'],True)
    if row['source'] == matching.THRESHOLD:
        cases = prior.route_samples(row)
        view = f'(MatchingProbes.thresholdView [{", ".join(map(matching.lean_instance,cases))}])'
    return view


def call(name, identifier, step, as_cnf, view, prefix_name):
    return (f'  PartitionProbes.probes "{identifier}" {str(step.endswith("matching")).lower()} '
            f'{EDGE_CAP} {WORD_CAP} {name} {name}_factor {prefix_name} {as_cnf} {view}')


def generate(data, catalogue):
    known = prior.primitives(data) | STEPS
    validate_primitives(data,known | COMPLEMENTS)
    lines = [*('import ' + i for i in dict.fromkeys(IMPORTS)), 'set_option autoImplicit false',
             'set_option warningAsError true', f'namespace NPFormal.{NAMESPACE}',
             'open ReductionRoute TypedGraphRoutes NumericRoutes', '']
    names, ids, calls = [], [], []
    for row in selected(data,catalogue):
        assert approved_fallback(row,data)
        source = row['source']
        nodes = NODES | {source:deletion.raw_node(source)} if row['steps'][0].startswith('GD03-') else NODES
        name, body = exact_declaration(row,nodes,known)
        lines.extend(body)
        names.append(name)
        ids.append(row['id'])
        last = row['steps'][-1]
        clausal = known[last][0]
        prefix = '.identity _'
        for step in reversed(row['steps'][:-1]):
            prefix = f'.cons ({known[step][4]}).toUniform ({prefix})'
        lines.extend((f'def {name}_prefix : Route {nodes[source]} {nodes[clausal]} :=',
                      f'  {prefix}', ''))
        as_cnf = 'id' if clausal == 'sat' else 'Subtype.val'
        calls.append(call(name,row['id'],last,as_cnf,source_view(row),f'{name}_prefix'))
    lines.extend((f'end NPFormal.{NAMESPACE}', ''))
    prelude = [f'import {NAMESPACE}', *('import ' + i for i in dict.fromkeys(PROBE_IMPORTS)),
               'open NPFormal NPFormal.CSPRouteProbes NPFormal.ReductionRoute',
               f'open NPFormal.{NAMESPACE}', matching.fixture_definitions(),
               'def partitionPrimitive {P : Problem} (id : String) (m : Bool) '
               '(asCNF : P.Instance → CNF) (r : ParsimoniousReduction P CliquePartitionWords.problem) '
               '(v : View P) : IO Unit :=',
               f'  PartitionProbes.probes id m {EDGE_CAP} {WORD_CAP} '
               '(.cons r.toUniform (.identity _)) (fun _ => rfl) (.identity _) asCNF v']
    return '\n'.join(lines), ('\n'.join(prelude), calls), names, ids


def sat_fixtures(domain):
    all_signs = tuple((a,b,c) for a in (1,-1) for b in (2,-2) for c in (3,-3))
    cases = [
        (0,()), (0,((),)), (3,()), (1,()), (2,()), (4,()),
        (2,((1,-1),(-2,2),(-2,2))), (2,((1,1,-2),(1,-2),(2,),(-1,1))),
        (3,((1,-3,-2),(2,-3),(3,-1),(1,-1))), (1,((1,),(-1,))),
        (3,((1,2,-3),)), (3,all_signs), (3,((1,2),(),(-3,))),
    ]
    if domain == 'sat':
        cases.append((3,((1,1,2,-3,-3),(1,2,-3))))
    return [CNF(n,rows,3 if domain == '3sat' else None) for n,rows in cases]


def graph_fixtures(domain):
    small = Graph(3,((0,1),(1,2)),False)
    empty = Graph(0,(),False)
    single = Graph(1,(),False)
    if domain == PARTITION:
        return [CliquePartition(g,k) for g,k in
                ((empty,-1),(empty,0),(single,0),(single,1),(small,1),(small,2),(small,2**128),(small,-2**128))]
    cases = ((empty,3),(single,3),(small,3)) if domain == THREE else (
        (empty,0),(single,0),(single,1),(small,1),(small,2),(small,2**128))
    return [Coloring(g,k,kind=domain) for g,k in cases]


def direct_calls():
    ordinary = []
    for key,(source,_,_,_,proof) in STEPS.items():
        expressions = list(map(lean_cnf,sat_fixtures(source)))
        as_cnf = 'id'
        method = 'sat'
        if source == '3sat':
            expressions = [f'⟨{e},by decide⟩' for e in expressions]
            as_cnf = 'Subtype.val'
            method = 'three'
        view = f'(ofBoolean {{NumericRouteProbes.{method} with samples := [{",".join(expressions)}]}})'
        ordinary.append(f'  partitionPrimitive "{key}" {str(key.endswith("matching")).lower()} {as_cnf} ({proof}) {view}')
    complements = []
    for key,(source,target,_,_,proof) in COMPLEMENTS.items():
        view = {'vertex-clique-partition':'partitionView',COLOR:'colorView',THREE:'threeView'}
        expressions = []
        for p in graph_fixtures(source):
            g = p.graph
            vertices = '[' + ','.join(f'({a},{b})' for a,b in g.edges) + ']'
            graph = f'PartitionProbes.listedInput {g.nvertices} {vertices} (by decide) (by decide)'
            if source == PARTITION:
                graph = f'⟨SatCliquePartitions.listed ({graph}),({p.threshold})⟩'
            elif source == COLOR:
                graph = f'⟨SatCliquePartitions.listed ({graph}),{p.colors}⟩'
            expressions.append(graph)
        samples = '['+','.join(expressions)+']'
        target_view = f'(PartitionProbes.{view[target]} [])'
        complements.append(f'  SetCoverProbes.primitive "{key}" ({proof}) '
                           f'(PartitionProbes.{view[source]} {samples}) {target_view}')
    return ordinary,complements
