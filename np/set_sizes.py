"""Independent source statistics and exact maps for ranks 11--12."""
from collections import Counter

from .classic import signed_bits

FUNCTIONS=('set_duality','set_to_ilp','vertex_cover_to_set')


def minimal_coverage_profile(supports, dimensions):
    """Measure distinct minimal supports without using the target constructor."""
    groups = {}
    for support in map(frozenset, supports):
        groups.setdefault(len(support), set()).add(support)
    smaller = set()
    frontier = []
    for size in sorted(groups):
        group = groups[size]
        frontier.extend(row for row in group if not any(other < row for other in smaller))
        smaller.update(group)
    frequencies = Counter(i for row in frontier for i in row)
    return dict(obligations=len(frontier), incidences=sum(map(len, frontier)),
                max_support=max(map(len, frontier), default=0),
                max_frequency=max(frequencies.values(), default=0),
                unused_coordinates=dimensions-len(frequencies))


def _compact_profile(p, dimensions):
    if p.kind == 'hitting-set':
        return minimal_coverage_profile(p.sets, dimensions)
    incidence = {}
    for i, row in enumerate(p.sets):
        for element in row:
            incidence.setdefault(element, set()).add(i)
    if len(incidence) != p.universe:
        return minimal_coverage_profile(((),), dimensions)
    return minimal_coverage_profile(incidence.values(), dimensions)


def environment(entry,p):
    fn=entry['function']
    if fn=='set_duality':
        v=p.parameters
        return dict(U=v['t'],T=v['u'],I=v['I'],SM=v['f_max'],FM=v['s_max'],
                    NE=sum(not any(i in r for r in p.sets) for i in range(p.universe)),K=p.threshold,BK=v['b_k'],
                    NW=v['witness_bits'])
    if fn=='vertex_cover_to_set':
        g=p.graph;cover=entry['options']['target_id']=='set-cover';v=g.nvertices;e=len(g.edges)
        degrees=list(map(len,g.adjacency))
        return dict(U=e if cover else v,T=v if cover else e,I=2*e,
                    SM=max(degrees,default=0) if cover else 2 if e else 0,
                    FM=2 if cover and e else 0 if cover else max(degrees,default=0),
                    NE=degrees.count(0) if cover else 0,K=p.threshold,BK=signed_bits((p.threshold,)),NW=v)
    if p.kind == 'set-cover':
        n,q = len(p.sets),p.universe
    else:
        n,q = p.universe,len(p.sets)
    if entry.get('options', {}).get('compact'):
        k = p.threshold
        dead = k < 0 or (k == 0 and q != 0)
        if dead or k == 0:
            return dict(N=0,M=int(dead),NZ=0,BA=1,BR=1,W=n,K=k,Dead=dead,Q=0,J=0)
        measured = _compact_profile(p, n)
        q,incidences = measured['obligations'],measured['incidences']
        dead = q != 0 and incidences == 0
        if dead:
            return dict(N=0,M=1,NZ=0,BA=1,BR=1,W=n,K=k,Dead=True,Q=q,J=0)
        active = k < n
        return dict(N=n,M=q+active,NZ=incidences+n*active,BA=1+int(active),
                    BR=signed_bits((k,)) if active else 1,W=n,K=k,Dead=False,Q=q,J=incidences)
    else:
        incidences = sum(map(len,p.sets))
    return dict(N=n,M=q+1,NZ=incidences+n,BA=2 if n else 1,BR=signed_bits((p.threshold,)))


def destination(entry):
    if entry['function']=='set_to_ilp':
        return dict(n='N',m='M',nnz='NZ',b_A='BA',b_rhs='BR',integer_payload_bits='N*M*BA+M*BR',signed=True,representation="'dense'",witness_bits='N')
    return dict(u='U',t='T',I='I',s_max='SM',f_max='FM',n_empty='NE',
                element_id_bits='max(1,bit_length(U-1))',set_id_bits='max(1,bit_length(T-1))',indexed_sets=True,
                k='K',b_k='BK',kind=repr(entry['target']),witness_bits='NW')


DEFINITIONS={
 'set_duality':{'U':'t_s','T':'u_s','I':'I_s','SM':'f_max_s','FM':'s_max_s','NE':'number of uncovered source universe elements','K':'k_s','BK':'b_k_s','NW':'source witness_bits; membership vector unchanged'},
 'set_to_ilp':{'N':'t_s for cover, u_s for hitting','q':'u_s for cover, t_s for hitting','M':'q+1','NZ':'I_s+N','BA':'2 if N>0 else 1','BR':'minimal signed width of coverage RHS -1 (q times) and k_s'},
 'vertex_cover_to_set':{'U':'e_s for cover, v_s for hitting','T':'v_s for cover, e_s for hitting','I':'2*e_s','SM':'cover: maximum degree; hitting:2 iff e_s>0 else 0','FM':'cover:2 iff e_s>0 else 0; hitting:maximum degree','NE':'cover:number of isolated vertices; hitting:0','K':'k_s','BK':'signed bit width of k_s','NW':'v_s'}
}


def spec(entry):
    definitions = DEFINITIONS[entry['function']]
    cases = [dict(condition='all valid source instances',destination=destination(entry))]
    if entry['function'] == 'set_to_ilp' and entry.get('options', {}).get('compact'):
        definitions = {
            'W':'t_s for cover, u_s for hitting',
            'K':'k_s',
            'F':'distinct inclusion-minimal obligation supports on the retained membership coordinates',
            'Q':'|F|', 'J':'sum_{A in F} |A|',
            'Dead':'K < 0, an empty obligation, or K = 0 with a nonempty list of obligations',
            'BR':'signed width of K on the active-budget branch',
        }
        format_fields = dict(signed=True,representation="'dense'")
        cases = [
            dict(condition='Dead', destination=dict(n=0,m=1,nnz=0,b_A=1,b_rhs=1,
                 integer_payload_bits=1,witness_bits=0,**format_fields)),
            dict(condition='K = 0', destination=dict(n=0,m=0,nnz=0,b_A=1,b_rhs=1,
                 integer_payload_bits=0,witness_bits=0,**format_fields)),
            dict(condition='K >= W', destination=dict(n='W',m='Q',nnz='J',b_A=1,b_rhs=1,
                 integer_payload_bits='(W+1)*Q',witness_bits='W',**format_fields)),
            dict(condition='0 < K < W', destination=dict(n='W',m='Q+1',nnz='J+W',b_A=2,b_rhs='BR',
                 integer_payload_bits='(2*W+BR)*(Q+1)',witness_bits='W',**format_fields)),
        ]
    return dict(id=entry['id'],source=entry['source'],target=entry['target'],counting='bijective',
                definitions=definitions,cases=cases,
                fiber_per_source_witness='1',optimality_status='explicit_baseline_not_global_literature_optimum',
                predictor='np.set_sizes.environment',evidence='SET_COVER.md; tests/test_set_cover.py')


def predict(entry,p):
    from .formulas import _expression
    env=environment(entry,p);result={}
    for key,value in destination(entry).items():
        result[key]=_expression(value,env) if isinstance(value,str) else value
        env[key+'_t']=result[key]
    return result
