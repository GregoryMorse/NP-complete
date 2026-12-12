"""Registry-matched typed routes through the two MaxSAT frontends."""

from np.families.maxsat import MaxSAT, WeightedMaxSAT
from np.formal.generate_numeric_routes import exact_declaration, validate_primitives
from np.model import CNF
from np.research.circuits.registered_sat_circuit import lean_cnf
from np.research.clique_partitions.partition_cnf_routes import declaration_primitives
from np.research.color_tables import raw_coloring_routes as base
from np.research.set_matching import registered_matching_ilp as prior
from np.routing import approved_fallback


NAMESPACE = 'RegisteredMaxSatOutgoing'
PROBE = 'MaxSatOutgoingProbes'
IMPORTS = (*base.IMPORTS[:-2], PROBE)
NODES = prior.NODES | {base.PARTITION: 'CliquePartitionWords.problem'}
VIEWS = {'maxsat': 'soft', 'weighted-partial-maxsat': 'weighted'}
STEPS = {
    f'K25-verifier-{source}-{target}': (source, target, 'domain_to_cnf',
        {'source_id': source, 'width_three': target=='3sat'}, f'MaxSatCNF.{compiler}')
    for source,compilers in (('maxsat',('maxSat','maxThree')),
                             ('weighted-partial-maxsat',('weightedSat','weightedThree')))
    for target,compiler in zip(('sat','3sat'),compilers,strict=True)
}


def selected(data, catalogue):
    known = base.primitives(data) | STEPS
    result = [r for r in catalogue['routes'] if r['counting']=='bijective' and r['steps'][0] in STEPS]
    assert all(set(r['steps']) <= known.keys() for r in result)
    return result


def weighted(n, rows, weights=(), hard=(), budget=0, bits=None):
    if bits is None:
        bits = max(1,max(weights,default=0).bit_length()),max(1,budget.bit_length())
    return WeightedMaxSAT(CNF(n,rows),weights,hard,budget,*bits)


def fixtures(source, large_layout=False):
    if source=='maxsat':
        cases = [MaxSAT(CNF(0,()),1),MaxSAT(CNF(1,()),0)]
        if not large_layout:
            cases.append(MaxSAT(CNF(1,((1,),)),1))
    else:
        cases = [weighted(0,((),),(1,),(True,)),weighted(0,())]
        if not large_layout:
            cases.append(weighted(1,((1,),),(1,),(False,),0))
    return cases


def lean_instance(p):
    tape = lean_cnf(p.cnf)
    if isinstance(p,MaxSAT):
        return f'(⟨{tape},({p.threshold})⟩ : MaxSatBridge.Threshold)'
    weights = ','.join(map(str,p.weights))
    hard = ','.join(str(flag).lower() for flag in p.hard)
    return (
        f'(let tape : CNF := {tape}; '
        f'(⟨tape,fun j => ([{hard}] : List Bool)[j.val]?.getD false,'
        f'fun j => ([{weights}] : List Nat)[j.val]?.getD 0,'
        f'{p.budget},{p.weight_bits},{p.budget_bits},by decide,by decide,by decide,by decide⟩'
        ' : MaxSatBridge.Weighted))'
    )


def generate(data, catalogue):
    known = base.primitives(data) | STEPS
    validate_primitives(data,known)
    lines = [*('import ' + i for i in dict.fromkeys(IMPORTS)), 'set_option autoImplicit false',
             'set_option warningAsError true', f'namespace NPFormal.{NAMESPACE}',
             'open ReductionRoute TypedGraphRoutes NumericRoutes','']
    names, ids, calls = [], [], []
    for row in selected(data,catalogue):
        assert approved_fallback(row,data), row['id']
        name, body = exact_declaration(row,NODES,declaration_primitives(row,known))
        lines.extend(body)
        names.append(name)
        ids.append(row['id'])
        stage = 'Small' if base.large_layout(row) else 'Live'
        calls.append(f'  RawColorProbes.route "{row["id"]}" {name} {name}_factor {VIEWS[row["source"]]+stage}')
    lines.extend((f'end NPFormal.{NAMESPACE}',''))
    prelude = [f'import {NAMESPACE}',f'open NPFormal NPFormal.{NAMESPACE}']
    for source,view in VIEWS.items():
        for stage in ('Small','Live'):
            vals = ','.join(lean_instance(p) for p in fixtures(source,large_layout=stage=='Small'))
            prelude.append(f'def {view+stage} := {PROBE}.{view} [{vals}]')
    return '\n'.join(lines),('\n'.join(prelude),calls),names,ids
