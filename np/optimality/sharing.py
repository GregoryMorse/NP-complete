"""Checked proof transport between compatible counting interfaces."""
from dataclasses import replace
from .relations import load_spec
from .spec import fibers, valid


def _verified(proof, **limits):
    from .exact import verify_certificate
    checked = verify_certificate(proof,**limits)
    if 'clauses' not in checked:
        raise ValueError('a feasible minimum certificate is required')
    return proof,load_spec(checked['specification'])


def _derived(kind, basis, spec, rule):
    from .exact import digest
    counts = fibers(spec,basis['clauses'])
    if not valid(spec,counts):
        raise ValueError('transported gadget violates the requested contract')
    lower=basis.get('unbounded_lower_contract') if basis.get('unbounded_auxiliary_minimum_constraints') else None
    if lower is not None:
        lower=dict(lower)
        if kind=='nae_reference_lift_v1' and lower['kind']=='uniform':
            lower['factor']*=2
        elif kind=='boolean_contract_lift_v1' and lower['kind']!='decision':
            if spec.contract=='decision' or spec.factor!=lower['factor']:
                lower=None
    return dict(schema_version=1,kind=kind,rule=rule,basis=basis,
                basis_sha256=digest(basis),specification=spec.json(),
                specification_sha256=digest(spec.json()),clauses=basis['clauses'],
                fiber_counts=counts,size=basis['size'],independently_proven=True,
                literal_optimal_at_minimum_clauses=basis.get('literal_optimal_at_minimum_clauses',False),
                global_reduction_optimality=False,
                unbounded_auxiliary_minimum_constraints=lower is not None,
                unbounded_lower_contract=lower)


def _allows_contract(source,target):
    if replace(source,contract=target.contract,factor=target.factor) != target:
        return False
    if source.contract == 'decision':
        return True  # Superset lower bound; target feasibility checked separately.
    if source.factor == target.factor and source.contract != 'decision' and target.contract != 'decision':
        return True
    capacity = source.capacity
    if capacity == 1 and target.contract == 'decision':
        return True
    return (getattr(source,'family','cnf') == 'nae'
            and getattr(source,'reference_mode','none') == 'free'
            and source.auxiliary == 1 and source.factor == 2
            and target.contract == 'decision')


def derive_contract(proof,contract,factor=1):
    basis,source = _verified(proof)
    target = replace(source,contract=contract,factor=factor)
    if not _allows_contract(source,target):
        raise ValueError('no applicable lower-bound inclusion or equivalence')
    return _derived('boolean_contract_lift_v1',basis,target,'contract_inclusion_or_capacity')


def derive_infeasibility(proof,contract,factor=1):
    from .exact import verify_certificate,digest
    checked=verify_certificate(proof)
    if 'clauses' in checked:
        raise ValueError('an infeasibility basis is required')
    source=load_spec(checked['specification'])
    target=replace(source,contract=contract,factor=factor)
    if source.contract!='decision' or not _allows_contract(source,target):
        raise ValueError('only broad decision infeasibility transports here')
    return dict(schema_version=1,kind='boolean_infeasibility_lift_v1',
                rule='decision_infeasibility_inclusion',basis=proof,basis_sha256=digest(proof),
                specification=target.json(),specification_sha256=digest(target.json()),
                independently_proven=True,global_reduction_optimality=False,
                scope='Whole finite-slot constraint template; inherited decision infeasibility.')


def relabel_boundary(proof, permutation, flips=0):
    """Cost-preserving signed port substitution; helpers/reference unchanged."""
    from .exact import verify_certificate,digest
    checked=verify_certificate(proof)
    source=load_spec(checked['specification'])
    permutation=tuple(permutation)
    if (any(type(i) is not int for i in permutation)
        or sorted(permutation)!=list(range(source.boundary))
        or type(flips) is not int or not 0<=flips<(1<<source.boundary)):
        raise ValueError('boundary bit permutation and flip mask required')
    def original(x):
        return sum((((x>>permutation[i])&1)^((flips>>i)&1))<<i for i in range(source.boundary))
    target=replace(source,relation=tuple(source.relation[original(x)] for x in range(1<<source.boundary)))
    result=dict(schema_version=1,kind='boundary_relabel_v1',rule='signed_boundary_substitution',
                basis=proof,basis_sha256=digest(proof),permutation=permutation,flips=flips,
                specification=target.json(),specification_sha256=digest(target.json()),
                independently_proven=True,global_reduction_optimality=False,
                unbounded_auxiliary_minimum_constraints=bool(checked.get('unbounded_auxiliary_minimum_constraints',False)),
                unbounded_lower_contract=checked.get('unbounded_lower_contract'))
    if 'clauses' in checked:
        def literal(lit):
            i=abs(lit)-1
            if i>=source.boundary:
                return lit
            return (permutation[i]+1)*(1 if lit>0 else -1)*(-1 if flips&(1<<i) else 1)
        rows=tuple(tuple(literal(lit) for lit in row) for row in checked['clauses'])
        counts=fibers(target,rows)
        if not valid(target,counts):
            raise AssertionError('boundary substitution disagrees with decoder')
        result.update(clauses=rows,fiber_counts=counts,size=checked['size'],
                      literal_optimal_at_minimum_clauses=checked.get('literal_optimal_at_minimum_clauses',False))
    return result


def lift_reference(proof):
    basis,source = _verified(proof)
    if getattr(source,'family',None) != 'nae' or source.reference_mode != 'anchored':
        raise ValueError('an anchored NAE certificate is required')
    target = replace(source,reference_mode='free',
                     contract='decision' if source.contract=='decision' else 'uniform',
                     factor=1 if source.contract=='decision' else 2*source.factor)
    return _derived('nae_reference_lift_v1',basis,target,'global_complement_pair')


def lift_reference_infeasibility(proof):
    from .exact import verify_certificate,digest
    checked=verify_certificate(proof)
    source=load_spec(checked['specification'])
    if ('clauses' in checked or getattr(source,'family',None)!='nae'
        or source.reference_mode!='anchored'):
        raise ValueError('whole-template anchored NAE infeasibility required')
    target=replace(source,reference_mode='free',
                   contract='decision' if source.contract=='decision' else 'uniform',
                   factor=1 if source.contract=='decision' else 2*source.factor)
    return dict(schema_version=1,kind='nae_reference_infeasibility_v1',
                rule='global_complement_pair',basis=proof,basis_sha256=digest(proof),
                specification=target.json(),specification_sha256=digest(target.json()),
                independently_proven=True,global_reduction_optimality=False,
                scope='Whole frozen template; paired reference phases preserve (in)feasibility.')


def symmetry_obstruction(spec):
    from .exact import digest
    if getattr(spec,'family',None) != 'nae' or spec.reference_mode == 'anchored':
        raise ValueError('unanchored NAE symmetry is required')
    if spec.reference_mode == 'none':
        mask=(1<<spec.boundary)-1
        witness=next((x for x,v in enumerate(spec.relation) if v != spec.relation[x ^ mask]),None)
        if witness is None:
            raise ValueError('boundary relation has no complement obstruction')
        rule='boundary_complement_closure'
    else:
        if spec.contract == 'decision' or spec.factor % 2 == 0 or not any(spec.relation):
            raise ValueError('no odd-fiber obstruction')
        witness=next(x for x,v in enumerate(spec.relation) if v)
        rule='even_normalized_fibers'
    return dict(schema_version=1,kind='nae_symmetry_obstruction_v1',rule=rule,
                specification=spec.json(),specification_sha256=digest(spec.json()),
                witness_boundary=witness,independently_proven=True,
                global_reduction_optimality=False,
                scope='All unanchored signed NAE formulas under this decoder; same obstruction for every number of additional private variables.')


def verify_derived(proof, *, max_nodes, seconds, depth):
    from .exact import digest,verify_certificate
    if (proof.get('schema_version') != 1 or proof.get('global_reduction_optimality') is not False
        or proof.get('independently_proven') is not True):
        raise ValueError('invalid derived certificate header')
    target=load_spec(proof['specification'])
    if digest(target.json()) != proof['specification_sha256']:
        raise ValueError('derived specification digest mismatch')
    if proof['kind']=='nae_symmetry_obstruction_v1':
        checked=symmetry_obstruction(target)
        if checked['rule']!=proof['rule'] or checked['witness_boundary']!=proof['witness_boundary']:
            raise ValueError('symmetry obstruction was modified')
        return checked
    if digest(proof['basis']) != proof['basis_sha256']:
        raise ValueError('basis digest mismatch')
    basis=verify_certificate(proof['basis'],max_nodes=max_nodes,seconds=seconds,_depth=depth+1)
    if proof['kind']=='nae_reference_infeasibility_v1':
        source=load_spec(basis['specification'])
        if ('clauses' in basis or 'clauses' in proof or getattr(source,'family',None)!='nae'
            or source.reference_mode!='anchored' or proof['rule']!='global_complement_pair'):
            raise ValueError('invalid infeasibility reference lift')
        expected=replace(source,reference_mode='free',
                         contract='decision' if source.contract=='decision' else 'uniform',
                         factor=1 if source.contract=='decision' else 2*source.factor)
        if target!=expected:
            raise ValueError('infeasibility reference lift changes the wrong contract')
        return proof
    if proof['kind']=='boolean_infeasibility_lift_v1':
        source=load_spec(basis['specification'])
        if ('clauses' in basis or 'clauses' in proof or source.contract!='decision'
            or not _allows_contract(source,target)
            or proof['rule']!='decision_infeasibility_inclusion'):
            raise ValueError('invalid infeasibility inclusion')
        return proof
    if proof['kind']=='boundary_relabel_v1':
        # The relabel constructor validates the same finite signed permutation.
        # Use the already checked basis without another recursive replay.
        permutation=tuple(proof['permutation']);flips=proof['flips']
        source=load_spec(basis['specification'])
        if (any(type(i) is not int for i in permutation)
            or sorted(permutation)!=list(range(source.boundary))
            or type(flips) is not int or not 0<=flips<(1<<source.boundary)):
            raise ValueError('invalid boundary relabeling')
        def original(x):
            return sum((((x>>permutation[i])&1)^((flips>>i)&1))<<i for i in range(source.boundary))
        expected=replace(source,relation=tuple(source.relation[original(x)] for x in range(1<<source.boundary)))
        if expected!=target or proof['rule']!='signed_boundary_substitution':
            raise ValueError('boundary relabeling changes the wrong relation')
        if (bool(proof.get('unbounded_auxiliary_minimum_constraints',False))
            !=bool(basis.get('unbounded_auxiliary_minimum_constraints',False))
            or digest(proof.get('unbounded_lower_contract'))!=digest(basis.get('unbounded_lower_contract'))):
            raise ValueError('relabeling forged the helper scope')
        if 'clauses' in basis:
            rows=[]
            for row in basis['clauses']:
                values=[]
                for lit in row:
                    i=abs(lit)-1
                    values.append(lit if i>=source.boundary else
                                  (permutation[i]+1)*(1 if lit>0 else -1)*(-1 if flips&(1<<i) else 1))
                rows.append(tuple(values))
            counts=fibers(target,rows)
            if (not valid(target,counts) or digest(rows)!=digest(proof['clauses'])
                or digest(counts)!=digest(proof['fiber_counts'])
                or digest(basis['size'])!=digest(proof['size'])
                or proof['literal_optimal_at_minimum_clauses']!=basis.get('literal_optimal_at_minimum_clauses',False)):
                raise ValueError('relabelled witness or size data modified')
        elif 'clauses' in proof:
            raise ValueError('infeasibility cannot transport a feasible witness')
        return proof
    if 'clauses' not in basis:
        raise ValueError('a feasible basis is required')
    source=load_spec(basis['specification'])
    if proof['kind']=='boolean_contract_lift_v1':
        if proof['rule']!='contract_inclusion_or_capacity' or not _allows_contract(source,target):
            raise ValueError('invalid contract implication')
    elif proof['kind']=='nae_reference_lift_v1':
        if getattr(source,'family',None)!='nae' or source.reference_mode!='anchored':
            raise ValueError('invalid reference basis')
        expected=replace(source,reference_mode='free',
                         contract='decision' if source.contract=='decision' else 'uniform',
                         factor=1 if source.contract=='decision' else 2*source.factor)
        if target!=expected or proof['rule']!='global_complement_pair':
            raise ValueError('invalid reference lift')
    checked=_derived(proof['kind'],basis,target,proof['rule'])
    for key in ('clauses','fiber_counts','size','literal_optimal_at_minimum_clauses',
                'unbounded_auxiliary_minimum_constraints','unbounded_lower_contract'):
        if digest(checked[key]) != digest(proof[key]):
            raise ValueError('derived witness or cost data modified')
    return checked
