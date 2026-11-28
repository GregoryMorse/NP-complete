"""Independent source statistics and exact maps for ranks 11--12."""
from .classic import signed_bits

FUNCTIONS=('set_duality','set_to_ilp','vertex_cover_to_set')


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
    n=p.parameters['witness_bits'];q=p.universe if p.kind=='set-cover' else len(p.sets)
    return dict(N=n,M=q+1,NZ=sum(map(len,p.sets))+n,BA=2 if n else 1,BR=signed_bits((-1,)*q+(p.threshold,)))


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
    return dict(id=entry['id'],source=entry['source'],target=entry['target'],counting='bijective',
                definitions=DEFINITIONS[entry['function']],cases=[dict(condition='all valid source instances',destination=destination(entry))],
                fiber_per_source_witness='1',optimality_status='explicit_baseline_not_global_literature_optimum',
                predictor='np.set_sizes.environment',evidence='SET_COVER.md; tests/test_set_cover.py')


def predict(entry,p):
    from .formulas import _expression
    env=environment(entry,p);result={}
    for key,value in destination(entry).items():
        result[key]=_expression(value,env) if isinstance(value,str) else value
        env[key+'_t']=result[key]
    return result
