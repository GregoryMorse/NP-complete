"""Registered routes that pass through the exact-one matching compiler."""

from itertools import product

from np.families.boolean import TripleFormula
from np.formal.generate_typed_routes import compile_exact
from np.research.graph_deletion.registered_routes import KINDS as DELETION_KINDS, raw_node, tables
from np.research.triples.routes import KINDS
from np.research.triples.verify import samples as triple_samples

from . import registered_routes as matching


NAMESPACE = 'RegisteredExactOneMatching'
STEPS = {
    'SM10-' + source: (source, matching.PERFECT, 'exact_one_to_perfect_matching', {'source_id':source},
                       f'(ExactOneMatching.reduction .{KINDS[source]} rfl rfl)')
    for source in ('1-in-3sat','positive-1-in-3sat')
}
IMPORTS = (*matching.IMPORTS, 'ExactOneMatchingWitnesses')
PROBE_IMPORTS = matching.PROBE_IMPORTS


def selected(data, catalogue):
    known = tables(data).keys() | matching.STEPS.keys() | STEPS.keys()
    return [route for route in catalogue['routes'] if route['counting'] == 'bijective'
            and STEPS.keys() & set(route['steps']) and set(route['steps']) <= known]


def direct_fixtures(domain):
    signed = domain == '1-in-3sat'
    literals = (-2,-1,1,2) if signed else (1,2)
    examples = triple_samples(domain,True)
    examples.extend(TripleFormula(2,(clause,),domain) for clause in product(literals,repeat=3))
    examples.extend((TripleFormula(3,(),domain),
                     TripleFormula(3,((1,2,3),(3,2,1)),domain),
                     TripleFormula(4,((4,2,4),(1,-2 if signed else 2,1)),domain)))
    return list(dict.fromkeys(examples))


def direct_view(source):
    kind = KINDS[source]
    examples = []
    for p in direct_fixtures(source):
        rows = '[' + ','.join('⟨' + ','.join(f'⟨{abs(lit)-1},{str(lit>0).lower()}⟩' for lit in row) + '⟩'
                              for row in p.clauses) + ']'
        examples.append(f'⟨⟨{p.nvars},{rows}⟩,by decide⟩')
    return f'{{TripleProbes.view .{kind} false with samples := [{", ".join(examples)}]}}'


def generate(data, catalogue):
    primitives = tables(data) | matching.STEPS | STEPS
    # These graph-deletion routes enter through the raw GD03 compiler.
    nodes = matching.NODES | {domain:raw_node(domain) for domain in DELETION_KINDS}
    module, runner, names, ids = compile_exact(
        data,selected(data,catalogue),nodes,primitives,namespace=NAMESPACE,location=NAMESPACE,
        imports=IMPORTS,views=matching.view,fixture_imports=PROBE_IMPORTS,
    )
    prelude,calls = runner.split('def main : IO Unit := do\n',1)
    prelude = prelude.replace(f'import NPFormal.{NAMESPACE}',f'import {NAMESPACE}')
    direct = [f'  SetCoverProbes.primitive "{identifier}" {proof} {direct_view(source)} {matching.view(target,False)}'
              for identifier,(source,target,_,_,proof) in STEPS.items()]
    return module,(prelude+matching.fixture_definitions(),calls.splitlines(),direct),names,ids
