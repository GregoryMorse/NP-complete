"""Verified finite-support and model-count bounds on otherwise arbitrary helpers."""
from .relations import load_spec
from .exact import digest,verify_certificate
from .spec import fibers,valid
from dataclasses import replace


def essential_ports(spec):
    return tuple(i for i in range(spec.boundary)
                 if any(spec.relation[x]!=spec.relation[x^(1<<i)] for x in range(1<<spec.boundary)))


def support_minimum(proof):
    checked=verify_certificate(proof)
    return _support_checked(proof,checked)


def _support_checked(proof,checked):
    if 'clauses' not in checked:
        raise ValueError('a feasible minimum certificate is required')
    spec=load_spec(checked['specification'])
    if spec.contract!='decision':
        raise ValueError('unused-helper padding is justified here only for decision')
    m=len(checked['clauses'])
    essential=essential_ports(spec)
    reserved=int(getattr(spec,'reference_mode','none')!='none')
    needed=reserved+max(0,spec.width*max(0,m-1)-len(essential))
    if spec.auxiliary<needed:
        raise ValueError('basis does not cover every active-helper support')
    result=dict(schema_version=1,kind='finite_support_minimum_v1',basis=proof,
                basis_sha256=digest(proof),specification=spec.json(),
                specification_sha256=digest(spec.json()),
                clauses=checked['clauses'],fiber_counts=checked['fiber_counts'],size=checked['size'],
                essential_boundary_ports=essential,required_helper_bound=needed,
                independently_proven=True,global_reduction_optimality=False,
                unbounded_auxiliary_minimum_constraints=True,
                unbounded_lower_contract=dict(kind='decision'),
                literal_optimal_at_minimum_clauses=checked.get('literal_optimal_at_minimum_clauses',False),
                scope='Minimum constraints over every finite helper count in this family/decoder/reference interface; retained boundary bits. No arbitrary-reduction claim.')
    if getattr(spec,'family','cnf')!='cnf':
        result['unbounded_auxiliary_minimum_occurrences']=3*m
    return result


def count_cube_minimum(upper,exclusions):
    checked=verify_certificate(upper)
    checked_exclusions=[verify_certificate(p) for p in exclusions]
    return _cube_checked(upper,checked,exclusions,checked_exclusions)


def specialize_minimum(proof,target,rows=None):
    checked=verify_certificate(proof)
    return _specialize_checked(proof,checked,target,rows)


def _specialize_checked(proof,checked,target,rows):
    if not checked.get('unbounded_auxiliary_minimum_constraints'):
        raise ValueError('an unbounded-helper minimum is required')
    source=load_spec(checked['specification'])
    if replace(source,auxiliary=target.auxiliary,contract=target.contract,factor=target.factor)!=target:
        raise ValueError('specialization changes the constraint interface')
    lower=checked['unbounded_lower_contract']
    if lower['kind']!='decision' and (target.contract=='decision' or target.factor!=lower['factor']):
        raise ValueError('counting lower bound does not imply this broader contract')
    rows=tuple(tuple(row) for row in (checked['clauses'] if rows is None else rows))
    counts=fibers(target,rows)
    if len(rows)!=len(checked['clauses']) or not valid(target,counts):
        raise ValueError('specialized upper bound does not achieve the proved minimum')
    size=dict(variables=target.nvars,auxiliary=target.auxiliary,clauses=len(rows),
              literals=sum(map(len,rows)),maximum_width=max(map(len,rows),default=0))
    literals=(getattr(target,'family','cnf')!='cnf' or
              (target==source and size['literals']==checked['size']['literals']
               and checked.get('literal_optimal_at_minimum_clauses',False)))
    return dict(schema_version=1,kind='unbounded_specialization_v1',basis=proof,
                basis_sha256=digest(proof),specification=target.json(),
                specification_sha256=digest(target.json()),clauses=rows,fiber_counts=counts,size=size,
                independently_proven=True,global_reduction_optimality=False,
                unbounded_auxiliary_minimum_constraints=True,unbounded_lower_contract=lower,
                literal_optimal_at_minimum_clauses=bool(literals),
                scope='A checked upper bound attains the inherited minimum over all helper counts in this interface and counting contract.')


def _cube_checked(upper,checked,exclusions,checked_exclusions):
    if 'clauses' not in checked:
        raise ValueError('a feasible upper bound is required')
    spec=load_spec(checked['specification'])
    if (getattr(spec,'family','cnf')!='cnf' or getattr(spec,'reference_mode','none')!='none'
        or spec.contract=='decision' or not any(spec.relation)):
        raise ValueError('a positive exact/uniform CNF projection relation is required')
    m=len(checked['clauses'])
    target_count=sum(spec.relation)*spec.factor
    # Every satisfiable M-clause CNF has a satisfying subcube of dimension
    # at least N-M: fix one true literal per clause in a satisfying assignment.
    maximum_helpers=max(-1,m-1+target_count.bit_length()-1-spec.boundary)
    minimum_helpers=(spec.factor-1).bit_length()
    needed=set(range(minimum_helpers,maximum_helpers+1))
    seen=set()
    for exclusion in checked_exclusions:
        other=load_spec(exclusion['specification'])
        if (replace(other,auxiliary=spec.auxiliary)!=spec
            or exclusion.get('kind')!='boolean_constraint_exclusion_v1'
            or exclusion['max_clauses']!=m-1 or exclusion.get('max_literals') is not None):
            raise ValueError('incompatible finite helper exclusion')
        seen.add(other.auxiliary)
    if seen!=needed:
        raise ValueError('finite exclusions do not cover the count-derived helper bound')
    return dict(schema_version=1,kind='count_cube_minimum_v1',basis=upper,
                basis_sha256=digest(upper),exclusions=exclusions,
                specification=spec.json(),specification_sha256=digest(spec.json()),
                clauses=checked['clauses'],fiber_counts=checked['fiber_counts'],size=checked['size'],
                independently_proven=True,global_reduction_optimality=False,
                target_model_count=target_count,maximum_competing_helpers=maximum_helpers,
                unbounded_auxiliary_minimum_constraints=True,
                unbounded_lower_contract=dict(kind='uniform',factor=spec.factor),
                literal_optimal_at_minimum_clauses=checked.get('literal_optimal_at_minimum_clauses',False),
                scope='Minimum CNF clauses for every finite private-helper count, fixed projection/factor/width. No unrestricted transformation claim.')


def verify_bound(proof, *, max_nodes, seconds, depth):
    if (proof.get('schema_version')!=1 or proof.get('independently_proven') is not True
        or proof.get('global_reduction_optimality') is not False):
        raise ValueError('invalid helper-bound certificate header')
    if digest(proof['basis'])!=proof['basis_sha256']:
        raise ValueError('helper-bound basis digest mismatch')
    # Reconstruct only from recursively checked bases, then compare every
    # semantic conclusion. No numerical optimizer result is trusted.
    checked=verify_certificate(proof['basis'],max_nodes=max_nodes,seconds=seconds,_depth=depth+1)
    if proof['kind']=='unbounded_specialization_v1':
        target=load_spec(proof['specification'])
        rebuilt=_specialize_checked(proof['basis'],checked,target,proof['clauses'])
    elif proof['kind']=='finite_support_minimum_v1':
        rebuilt=_support_checked(proof['basis'],checked)
    else:
        checked_exclusions=[verify_certificate(p,max_nodes=max_nodes,seconds=seconds,_depth=depth+1)
                            for p in proof['exclusions']]
        rebuilt=_cube_checked(proof['basis'],checked,proof['exclusions'],checked_exclusions)
    for key in ('specification','specification_sha256','size','clauses','fiber_counts',
                'unbounded_auxiliary_minimum_constraints','unbounded_auxiliary_minimum_occurrences',
                'essential_boundary_ports','required_helper_bound','target_model_count',
                'maximum_competing_helpers','literal_optimal_at_minimum_clauses'):
        if digest(rebuilt.get(key))!=digest(proof.get(key)):
            raise ValueError('helper-bound conclusion was modified')
    if digest(rebuilt['unbounded_lower_contract'])!=digest(proof['unbounded_lower_contract']):
        raise ValueError('helper-bound counting scope was modified')
    return rebuilt
