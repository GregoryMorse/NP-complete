"""Bounded exhaustive minimum-clause checker, independent of a MIP solver."""
import hashlib
import json
import time
from .spec import boundary_masks, clause_universe, fibers, valid, full_mask, semantic_catalog
from .relations import load_spec


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def search(spec, max_clauses, *, max_literals=None, max_nodes=2_000_000, seconds=30.0):
    """Complete subset search with monotone, count-safe pruning.

    Adding clauses only removes models. A partial CNF with too few extensions
    at a positive boundary can never be repaired. No growing cache is used.
    An interrupted search explicitly returns incomplete, never infeasible.
    """
    if type(max_clauses) is not int or not 0 <= max_clauses <= 64:
        raise ValueError('clause bound must be between zero and 64')
    if type(max_nodes) is not int or max_nodes < 1 or not 0 < seconds <= 3600:
        raise ValueError('positive bounded search resources required')
    if max_literals is not None and (type(max_literals) is not int or max_literals < 0):
        raise ValueError('nonnegative optional literal budget required')
    started = time.monotonic()
    full = full_mask(spec)
    masks = boundary_masks(spec)
    positive = tuple(mask for truth, mask in zip(spec.relation, masks) if truth)
    minimum = 1 if spec.contract == 'decision' else spec.factor

    def enough(live):
        return all((live & mask).bit_count() >= minimum for mask in positive)

    universe = tuple(clause_universe(spec))
    entries = semantic_catalog(spec)
    admissible = tuple((c, m) for c, m in entries if enough(full & ~m))
    if len(admissible) > 4096:
        raise ValueError('independent enumeration clause budget exceeded')
    nodes, lower_complete = 0, -1
    for bound in range(max_clauses + 1):
        def visit(start, left, live, chosen, literal_room):
            nonlocal nodes
            nodes += 1
            if nodes > max_nodes or time.monotonic() - started > seconds:
                raise TimeoutError('independent proof replay budget exhausted')
            if valid(spec, tuple((live & mask).bit_count() for mask in masks)):
                return chosen
            if not left:
                return None
            for i in range(start, len(admissible)):
                clause, killed = admissible[i]
                if literal_room is not None and len(clause) > literal_room:
                    continue
                updated = live & ~killed
                if updated == live or not enough(updated):
                    continue
                found = visit(i + 1, left - 1, updated, chosen + (clause,),
                              None if literal_room is None else literal_room - len(clause))
                if found is not None:
                    return found
            return None
        try:
            answer = visit(0, bound, full, (), max_literals)
        except TimeoutError:
            return dict(status='incomplete', complete_through=lower_complete, nodes=nodes,
                        elapsed_seconds=time.monotonic() - started,
                        admissible_clauses=len(admissible), total_clauses=len(universe))
        if answer is not None:
            return dict(status='minimum_found', clauses=answer, minimum_clauses=len(answer),
                        complete_through=lower_complete, nodes=nodes,
                        elapsed_seconds=time.monotonic() - started,
                        admissible_clauses=len(admissible), total_clauses=len(universe))
        lower_complete = bound
        if not admissible:
            return dict(status='infeasible_entire_template', complete_through=bound, nodes=nodes,
                        elapsed_seconds=time.monotonic() - started,
                        admissible_clauses=0, total_clauses=len(universe))
    return dict(status='no_gadget_within_bound', complete_through=lower_complete, nodes=nodes,
                elapsed_seconds=time.monotonic() - started,
                admissible_clauses=len(admissible), total_clauses=len(universe))


def certify(spec, clauses, *, max_nodes=2_000_000, seconds=30.0, prove_literals=False, method='subsets'):
    clauses = tuple(tuple(c) for c in clauses)
    counts = fibers(spec, clauses)
    if not valid(spec, counts):
        raise ValueError('proposed gadget violates its fiber contract')
    if len(set(clauses)) != len(clauses):
        raise ValueError('duplicate clauses cannot certify minimum size')
    if method not in ('subsets','witness_cover'):
        raise ValueError('unknown independent proof search method')
    if method=='witness_cover':
        if 'family' not in spec.json():
            raise ValueError('witness-cover certificates require the explicit family schema')
        from .cover import cover_search
        searcher=cover_search
    else:
        searcher=search
    lower = searcher(spec, max(0, len(clauses) - 1), max_nodes=max_nodes, seconds=seconds)
    optimal = (not clauses or lower['status'] in ('infeasible_entire_template', 'no_gadget_within_bound'))
    kind = ('cnf_projection_minimum_clause_v1' if 'family' not in spec.json()
            else 'boolean_constraint_minimum_v1')
    if method=='witness_cover':
        kind='boolean_constraint_cover_minimum_v1'
    result = dict(schema_version=1, kind=kind,
                specification=spec.json(), specification_sha256=digest(spec.json()),
                clauses=clauses, fiber_counts=counts,
                size=dict(variables=spec.nvars, auxiliary=spec.auxiliary,
                          clauses=len(clauses), literals=sum(map(len, clauses)),
                          maximum_width=max(map(len, clauses), default=0)),
                lower_bound=lower, independently_proven=optimal,
                scope='Full frozen constraint universe and explicit decoder/witness domain at declared slots; minimum constraint count only.',
                global_reduction_optimality=False)
    if prove_literals:
        count = sum(map(len, clauses))
        if getattr(spec,'family','cnf')!='cnf':
            result['literal_lower_bound']=dict(status='fixed_arity',arity=3)
            result['literal_optimal_at_minimum_clauses']=bool(optimal)
            return result
        literal_lower = (searcher(spec, len(clauses), max_literals=count - 1,
                                max_nodes=max_nodes, seconds=seconds) if count else None)
        result['literal_lower_bound'] = literal_lower
        result['literal_optimal_at_minimum_clauses'] = bool(optimal and (
            count == 0 or literal_lower['status'] in ('infeasible_entire_template', 'no_gadget_within_bound')))
    return result


def certify_infeasible(spec):
    """Certificate for the strong zero-admissible-clause obstruction."""
    result = search(spec, 0)
    if result['status'] != 'infeasible_entire_template':
        raise ValueError('no whole-template infeasibility proof from this method')
    kind = ('cnf_projection_infeasible_v1' if 'family' not in spec.json()
            else 'boolean_constraint_infeasible_v1')
    return dict(schema_version=1, kind=kind,
                specification=spec.json(), specification_sha256=digest(spec.json()),
                independently_proven=True, global_reduction_optimality=False,
                argument='Empty CNF fails; every individual clause destroys a required positive fiber. Adding more clauses cannot repair it.',
                lower_bound=result)


def certify_exclusion(spec,max_clauses,*,max_literals=None,max_nodes=2_000_000,seconds=30.0):
    lower=search(spec,max_clauses,max_literals=max_literals,max_nodes=max_nodes,seconds=seconds)
    if lower['status'] not in ('no_gadget_within_bound','infeasible_entire_template'):
        raise ValueError('finite cost exclusion has not been proved')
    return dict(schema_version=1,kind='boolean_constraint_exclusion_v1',
                specification=spec.json(),specification_sha256=digest(spec.json()),
                max_clauses=max_clauses,max_literals=max_literals,lower_bound=lower,
                independently_proven=True,global_reduction_optimality=False,
                scope='No formula inside the stated clause/literal budget at fixed slots.')


def verify_certificate(certificate, *, max_nodes=2_000_000, seconds=30.0, _depth=0):
    if _depth > 16:
        raise ValueError('certificate derivation depth exceeded')
    if certificate.get('kind')=='witness_cover_trace_v1':
        from .witness_cover import replay
        return replay(load_spec(certificate['specification']),certificate)
    if certificate.get('kind')=='witness_columns_minimum_v1':
        from .columns import verify_column_certificate
        return verify_column_certificate(certificate,max_nodes=max_nodes,seconds=seconds)
    if certificate.get('kind') in ('finite_support_minimum_v1','count_cube_minimum_v1','unbounded_specialization_v1'):
        from .bounds import verify_bound
        return verify_bound(certificate,max_nodes=max_nodes,seconds=seconds,depth=_depth)
    if certificate.get('kind')=='boolean_constraint_exclusion_v1':
        if (certificate.get('schema_version')!=1 or certificate.get('independently_proven') is not True
            or certificate.get('global_reduction_optimality') is not False):
            raise ValueError('invalid exclusion certificate header')
        spec=load_spec(certificate['specification'])
        if digest(spec.json())!=certificate['specification_sha256']:
            raise ValueError('exclusion specification digest mismatch')
        return certify_exclusion(spec,certificate['max_clauses'],max_literals=certificate['max_literals'],
                                 max_nodes=max_nodes,seconds=seconds)
    if certificate.get('kind') == 'boolean_representation_infeasible_v1':
        from .representation import certify_unrepresentable
        if (certificate.get('schema_version') != 1
            or certificate.get('independently_proven') is not True
            or certificate.get('global_reduction_optimality') is not False):
            raise ValueError('invalid representation certificate header')
        spec = load_spec(certificate['specification'])
        if digest(spec.json()) != certificate['specification_sha256']:
            raise ValueError('representation specification mismatch')
        return certify_unrepresentable(spec,max_nodes=max_nodes,seconds=seconds)
    if certificate.get('kind') in ('boolean_contract_lift_v1', 'boolean_infeasibility_lift_v1',
                                  'nae_reference_lift_v1', 'nae_symmetry_obstruction_v1',
                                  'nae_reference_infeasibility_v1',
                                  'boundary_relabel_v1'):
        from .sharing import verify_derived
        return verify_derived(certificate, max_nodes=max_nodes, seconds=seconds, depth=_depth)
    if (certificate.get('schema_version') != 1
        or certificate.get('kind') not in ('cnf_projection_minimum_clause_v1', 'cnf_projection_infeasible_v1',
                                          'boolean_constraint_cover_minimum_v1',
                                          'boolean_constraint_minimum_v1', 'boolean_constraint_infeasible_v1')
        or certificate.get('global_reduction_optimality') is not False):
        raise ValueError('unsupported or overstated certificate')
    spec = load_spec(certificate['specification'])
    if digest(spec.json()) != certificate['specification_sha256']:
        raise ValueError('specification digest mismatch')
    if (certificate.get('unbounded_auxiliary_minimum_constraints',False)
        or certificate.get('unbounded_lower_contract') is not None):
        raise ValueError('a fixed-slot certificate cannot assert an unbounded-helper theorem')
    if certificate['kind'].startswith('cnf_projection') != ('family' not in spec.json()):
        raise ValueError('certificate kind disagrees with its constraint family schema')
    if certificate['kind'].endswith('infeasible_v1'):
        if certificate['independently_proven'] is not True:
            raise ValueError('incomplete infeasibility claim')
        return certify_infeasible(spec)
    checked = certify(spec, certificate['clauses'], max_nodes=max_nodes, seconds=seconds,
                      prove_literals='literal_lower_bound' in certificate,
                      method='witness_cover' if certificate['kind']=='boolean_constraint_cover_minimum_v1' else 'subsets')
    for key in ('size', 'fiber_counts'):
        if digest(checked[key]) != digest(certificate[key]):
            raise ValueError('certificate witness data was modified')
    if not certificate['independently_proven'] or not checked['independently_proven']:
        raise ValueError('no complete independent optimality proof')
    if (certificate.get('literal_optimal_at_minimum_clauses')
        and not checked.get('literal_optimal_at_minimum_clauses')):
        raise ValueError('literal optimum claim failed independent replay')
    return checked
