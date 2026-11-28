"""Reviewed fallback paths and explicit source-to-final closed forms."""

import json
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.formulas import _graph_spec,formula_spec


def tsp_vector(v,metric=False):
    if metric:
        return {"n_v":v,"m_e":"n_v_t*(n_v_t-1)/2","b_w":"2","B":"n_v_t",
                "b_B":"max(1,bit_length(n_v_t))","integer_payload_bits":"n_v_t*(n_v_t-1)+b_B_t",
                "signed_weights":False,"complete":True,"tour_sum_bound":"3*n_v_t"}
    return {"n_v":v,"m_e":"n_v_t*(n_v_t-1)/2","b_w":"1","B":"0",
            "b_B":"1","integer_payload_bits":"n_v_t*(n_v_t-1)/2+1",
            "signed_weights":False,"complete":True,"tour_sum_bound":"n_v_t"}


def cnf_cases(target="tsp",split=False,metric=False):
    def vector(v,e):
        return tsp_vector(v,metric) if target=="tsp" else _graph_spec(v,e,False)
    return [
        {"condition":"z_s>0","destination":vector("0","0")},
        {"condition":"n_s=m_s=0","destination":vector("3" if target=="tsp" else "6","6")},
        {"condition":"m_s=0 and n_s>0","destination":vector("9*n_s+3","12*n_s+3")},
        {"condition":"m_s>0 and z_s=0","destination":vector(
            "9*n_s+126*L_s-96*m_s+51"+("+477*S" if split else ""),
            "12*n_s+171*L_s-130*m_s+68"+("+648*S" if split else ""))}]


def main():
    records=[]
    def add(identifier,source,target,steps,cases,admission="fallback",**extra):
        records.append({"id":identifier,"source":source,"target":target,"steps":steps,"counting":"bijective",
                        "admission":admission,"status":"tested","witness_argument_recorded":True,
                        "boundary_tests_passed":True,"counting_tests_passed":True,
                        "review_basis":"no_direct_bijection_in_current_registry" if admission=="fallback" else "direct_exists_reference_only",
                        "review_scope":"registered_implementations_only","literature_optimality_audited":False,
                        "closed_form":{"definitions":{"z_s":"number of source empty clauses","S":"sum(max(width-3,0))"},"cases":cases},
                        "evidence":"COMPOSITION.md; tests/test_routing.py; inherited primitive bijection arguments/count tests",**extra})
    for source,identifier in (("sat","C01-sat-tsp"),("3sat","C02-3sat-tsp")):
        add(identifier,source,"tsp",["H06-"+source,"H05Z"],cnf_cases(),
            endpoint_count_scope="empty-universe SAT yes/no; larger graph-to-TSP inherits primitive counting proof and tests")
        add('CREF-metric-'+source+'-tsp',source,'tsp',['H06-'+source,'H05'],cnf_cases(metric=True),'reference',
            output_scenario='positive_metric',review_basis='distinct_positive_metric_output_scenario')
    add("C03-dhc-tsp","directed-hamiltonian-cycle","tsp",["H02","H05Z"],[
        {"condition":"v_s<2","destination":tsp_vector("0")},
        {"condition":"v_s>=2","destination":tsp_vector("3*v_s")}],
        endpoint_count_scope="all digraphs through v=2 plus a directed triangle")
    add('CREF-metric-dhc-tsp','directed-hamiltonian-cycle','tsp',['H02','H05'],[
        {'condition':'v_s<2','destination':tsp_vector('0',True)},
        {'condition':'v_s>=2','destination':tsp_vector('3*v_s',True)}],'reference',
        output_scenario='positive_metric',review_basis='distinct_positive_metric_output_scenario')
    for suffix,target,last in (("dhc","directed-hamiltonian-cycle","H03-sat"),
                               ("uhc","undirected-hamiltonian-cycle","H06-sat")):
        directed=suffix=="dhc"
        add("C04-tsp-dhc" if directed else "C05-tsp-uhc","tsp",target,["T01-sat",last],[
            {"condition":"v_s<3","destination":_graph_spec("0","0",directed)},
            {"condition":"v_s>=3","destination":_graph_spec(
                "3*N_c+42*L_c-32*M_c+17" if directed else "9*N_c+126*L_c-96*M_c+51",
                "6*N_c+87*L_c-66*M_c+34" if directed else "12*N_c+171*L_c-130*M_c+68",directed)}],
            endpoint_count_scope="tiny/vacuous-budget end-to-end counts; larger cases inherit primitive proofs and circuit/count tests")
        definitions=formula_spec({"id":"T01-sat","function":"tsp_to_cnf","source":"tsp","target":"sat", "counting":"bijective"})["definitions"].copy()
        definitions.update(N_c="P+1+G_d+v_s*H+3*A+C",M_c="1+M_d+H*(4*v_s-2)+R+10*A+3*C+Z",
                           L_c="1+L_d+H*(10*v_s-6)+R+30*A+7*C+2*Z")
        records[-1]["closed_form"]["definitions"]=definitions
    add("CREF-sat-dhc-uhc","sat","undirected-hamiltonian-cycle",["H03-sat","H02"],cnf_cases("graph"),"reference",
        comparison={"direct":"H06-sat","ordinary_case":"same output vector; explicit intermediates retained",
                    "empty_universe_true_case":"route has 6 vertices/6 edges; direct uses 3/3"})
    add("CREF-sat-3sat-dhc-uhc","sat","undirected-hamiltonian-cycle",["R02P","H03-3sat","H02"],cnf_cases("graph",True),"reference",
        comparison={"direct":"H06-sat","domain":"m_s>0 and z_s=0; S>=0",
                    "route_minus_direct":{"n_v":"477*S","m_e":"648*S"},
                    "certificate":"coefficientwise nonnegative; strictly larger on S>0"})
    # Sparse backbone closure. These are explicit baselines, not an assertion
    # that minimum hop count minimizes output size or construction time.
    from collections import deque
    from np.registry import registry,catalog
    from np.routing import certified_primitive
    primitives=[r for r in registry()['implementations'] if certified_primitive(r)]
    data=registry()
    selected=list(data['frontier'].get('implemented_problem_ids',[r['id'] for r in catalog()[:data['frontier']['implemented_k']]]))
    selected += [r['id'] for r in data.get('explicit_variant_nodes',[]) if r['id'] not in selected]
    direct={(r['source'],r['target']) for r in primitives}
    for source in selected:
        for target in selected:
            if source==target or (source,target) in direct or any(r['source']==source and r['target']==target and r['admission']=='fallback' for r in records):continue
            queue=deque([(source,[])])
            seen={source};path=None
            while queue:
                node,steps=queue.popleft()
                if node==target:path=steps;break
                edges=sorted((r for r in primitives if r['source']==node and r['target']!=node),key=lambda r:(
                    r.get('output_scenario')=='positive_metric',
                    'counter' in r['id'] or 'direct' in r.get('options',{}).get('encoding',''),r['id']))
                for edge in edges:
                    if edge['target'] not in seen:
                        seen.add(edge['target']);queue.append((edge['target'],steps+[edge['id']]))
            if path is None:continue  # Raw coloring needs the separately checked recovery track.
            lookup={r['id']:r for r in primitives}
            records.append(dict(id='C10-'+source+'-'+target,source=source,target=target,steps=path,counting='bijective',
                                admission='fallback',status='tested',witness_argument_recorded=True,boundary_tests_passed=True,counting_tests_passed=True,
                                review_basis='no_direct_bijection_in_current_registry',review_scope='registered_implementations_only',literature_optimality_audited=False,
                                parameter_program=[dict(variant=i,formula=formula_spec(lookup[i])) for i in path],
                                formula_semantics='Exact functional substitution of stage maps; stage shape statistics are computed from the preceding deterministic construction, never guessed from n,m,k.',
                                evidence='CLASSIC.md; COMPOSITION.md; tests/test_classic.py; primitive universal bijection arguments and finite counts',
                                endpoint_count_scope='active square on zero/one-witness boundary fixtures; nontrivial new-domain primitives exhaustively counted separately'))
    from np.routing import certified_recoverable
    recovery=[r for r in registry()['implementations'] if certified_recoverable(r)]
    lookup={r['id']:r for r in recovery}
    for source in selected:
        for target in selected:
            if source==target or any((r['source'],r['target'])==(source,target) for r in recovery) or any((r['source'],r['target'])==(source,target) and r['admission']=='fallback' for r in records):continue
            queue=deque([(source,[])]);seen={source};path=None
            while queue:
                node,steps=queue.popleft()
                if node==target:path=steps;break
                for edge in sorted((r for r in recovery if r['source']==node and r['target']!=node),key=lambda r:(r['counting']!='bijective',r.get('output_scenario')=='positive_metric',r['id'])):
                    if edge['target'] not in seen:seen.add(edge['target']);queue.append((edge['target'],steps+[edge['id']]))
            if path is None:raise ValueError(('missing recoverable route',source,target))
            from np.counting_contracts import factor_fields
            fields=factor_fields([lookup[identifier] for identifier in path])
            factor=fields.get('count_factor','product of evaluated stage factors')
            records.append(dict(id='C25-factor-'+source+'-'+target,source=source,target=target,steps=path,
                counting='constant_factor',**fields,uniform_fiber_proved=True,
                admission='count_recovery_fallback',status='tested',witness_argument_recorded=True,boundary_tests_passed=True,counting_tests_passed=True,
                review_scope='registered_implementations_only',review_basis='no_direct_count_recovery_in_current_registry',literature_optimality_audited=False,
                parameter_program=[dict(variant=i,formula=formula_spec(lookup[i])) for i in path],
                count_equation=f'#target={factor}*#source',recovery=f'#source=#target/{factor}',
                evidence='K25.md; tests/test_k25.py; composition of proved uniform witness fibers',
                endpoint_count_scope='all ordered cells on boundary fixtures; nontrivial primitive counts and local gadget truth tables separately'))
    data={"schema_version":1,"policy_date":"2026-10-28","routes":records,
          "policy":"Exact and uniform-factor tracks are separate; reviewed missing-direct baselines are not globally optimality-certified.",
          "identity":"generic zero-hop identity only for implemented witness relations",
          "composition_proof":"composition of validated witness bijections is a bijection; maps encode forward/decode backward",
          "efficiency_note":"Path length alone is not cost. Registered missing-direct fallbacks have bounded review scope, not global best-known certification."}
    path=ROOT/'routes.json'
    temporary=path.with_suffix('.json.tmp')
    with temporary.open('w',encoding='utf-8',newline='\n') as output:
        json.dump(data,output,indent=2)
        output.write('\n')
    temporary.replace(path)
    print(f"Wrote {len(records)} route records")


if __name__=="__main__":main()
