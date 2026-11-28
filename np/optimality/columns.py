"""Canonical witness columns: finite signed-template bounds for all helpers.

For each positive boundary choose one completion. A helper is then a Boolean
column on those rows. Equal/complementary columns can be identified using
signed substitutions. The complete signed catalogs are closed under this
operation, with CNF tautologies/repetitions normalized away. Thus one helper
per missing column pair suffices for a decision-preserving representative.
"""
from dataclasses import replace
from .relations import load_spec
from .spec import fibers,valid
from .exact import digest
from .cover import cover_search


def canonical_matrix(spec):
    if spec.contract!='decision' or getattr(spec,'reference_mode','none')=='free':
        raise ValueError('decision interface with absent or explicitly anchored reference required')
    positive=tuple(x for x,v in enumerate(spec.relation) if v)
    if not positive:
        raise ValueError('at least one positive boundary row required')
    full=(1<<len(positive))-1
    pair=lambda column:min(column,full ^ column)
    boundary_columns=tuple(sum(((x>>i)&1)<<j for j,x in enumerate(positive)) for i in range(spec.boundary))
    used={pair(c) for c in boundary_columns}
    reserved=int(getattr(spec,'reference_mode','none')=='anchored')
    if reserved:
        used.add(0)
    pair_count=1<<(len(positive)-1)
    helper_count=reserved+pair_count-len(used)
    if spec.boundary+helper_count>12:
        raise ValueError('complete witness-column bound exceeds this finite backend')
    missing=tuple(column for column in range(pair_count) if column not in used)
    canonical=replace(spec,auxiliary=helper_count)
    selected=0
    for j,x in enumerate(positive):
        row=x
        for i,column in enumerate(missing):
            row |= ((column>>j)&1)<<(spec.boundary+reserved+i)
        selected |= 1<<row
    return canonical,selected,dict(positive_boundary_rows=positive,
        boundary_columns=boundary_columns,represented_column_pairs=tuple(sorted(used)),
        missing_column_pairs=missing,required_helpers=helper_count)


def certify_column_minimum(spec,rows,*,max_nodes=2_000_000,seconds=30.0):
    rows=tuple(tuple(row) for row in rows)
    counts=fibers(spec,rows)
    if spec.contract!='decision' or not valid(spec,counts):
        raise ValueError('a valid decision upper bound is required')
    canonical,selected,matrix=canonical_matrix(spec)
    m=len(rows)
    lower=cover_search(canonical,max(0,m-1),fixed_witnesses=selected,
                       max_nodes=max_nodes,seconds=seconds)
    if m and lower['status']!='no_gadget_within_bound':
        raise ValueError('canonical column cover has not proved the proposed minimum')
    triple=getattr(spec,'family','cnf')!='cnf'
    return dict(schema_version=1,kind='witness_columns_minimum_v1',
                specification=spec.json(),specification_sha256=digest(spec.json()),
                canonical_specification=canonical.json(),canonical_witnesses=selected,
                column_matrix=matrix,lower_bound=lower,clauses=rows,fiber_counts=counts,
                size=dict(variables=spec.nvars,auxiliary=spec.auxiliary,clauses=m,
                          literals=sum(map(len,rows)),maximum_width=max(map(len,rows),default=0)),
                independently_proven=True,global_reduction_optimality=False,
                unbounded_auxiliary_minimum_constraints=True,
                unbounded_lower_contract=dict(kind='decision'),
                literal_optimal_at_minimum_clauses=triple,
                scope='Minimum constraints over every finite helper count in this full signed catalog and retained-boundary/reference interface. No arbitrary NP-reduction claim.')


def verify_column_certificate(proof,*,max_nodes,seconds):
    if (proof.get('schema_version')!=1 or proof.get('independently_proven') is not True
        or proof.get('global_reduction_optimality') is not False):
        raise ValueError('invalid witness-column certificate header')
    spec=load_spec(proof['specification'])
    checked=certify_column_minimum(spec,proof['clauses'],max_nodes=max_nodes,seconds=seconds)
    for key in ('specification_sha256','canonical_specification','canonical_witnesses','column_matrix',
                'size','fiber_counts','unbounded_auxiliary_minimum_constraints',
                'unbounded_lower_contract','literal_optimal_at_minimum_clauses'):
        if digest(checked[key])!=digest(proof[key]):
            raise ValueError('canonical column bound or witness data modified')
    return checked
