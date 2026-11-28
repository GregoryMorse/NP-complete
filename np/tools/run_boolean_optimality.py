"""Build a serial three-contract Boolean gadget proof portfolio."""
import json
import sys
from collections import Counter
from dataclasses import replace
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.optimality.memory import limit_memory,peak_memory
from np.optimality.relations import make_spec,load_spec
from np.optimality.exact import certify,certify_exclusion,digest,verify_certificate
from np.optimality.program import synthesize_exact
from np.optimality.sharing import (derive_contract,derive_infeasibility,lift_reference,
                                  lift_reference_infeasibility,relabel_boundary,symmetry_obstruction)
from np.optimality.bounds import support_minimum,specialize_minimum,count_cube_minimum
from np.optimality.columns import certify_column_minimum
from np.families.boolean_gadgets import exact_one_or,nae_or
from np.registry import registry


def main():
    memory=limit_memory(2000)
    folder=ROOT/'results/optimality/boolean'
    folder.mkdir(parents=True,exist_ok=True)
    records=[];assets=[];proofs={}

    def add(key,proof,source,*,asset=False):
        verify_certificate(proof)
        path=folder/(key+'.json');path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(json.dumps(dict(certificate=proof),indent=2)+'\n',encoding='utf-8')
        proofs[key]=proof
        if asset:
            assets.append(dict(id=key,path=str(path.relative_to(ROOT)).replace('\\','/'),kind=proof['kind']))
            return proof
        spec=load_spec(proof['specification'])
        record=dict(id=key,source=source,source_relation=spec.relation,family=getattr(spec,'family','cnf'),
                    reference_mode=getattr(spec,'reference_mode','none'),auxiliary=spec.auxiliary,
                    contract=spec.contract,factor=spec.factor,
                    status='minimum' if 'clauses' in proof else 'infeasible',
                    proof_kind=proof['kind'],path=str(path.relative_to(ROOT)).replace('\\','/'),
                    unbounded_helper_constraint_minimum=proof.get('unbounded_auxiliary_minimum_constraints',False))
        if 'clauses' in proof:
            counts=proof['fiber_counts'];positive=[n for truth,n in zip(spec.relation,counts) if truth]
            q=positive[0] if positive and len(set(positive))==1 else None
            record.update(size=proof['size'],source_count=sum(spec.relation),target_count=sum(counts),
                          observed_counting='exact' if q==1 else 'uniform' if q is not None else 'nonuniform',
                          observed_factor=q,strict_count_increase=sum(counts)>sum(spec.relation),
                          physical_gadget_sha256=digest(dict(family=getattr(spec,'family','cnf'),nvars=spec.nvars,clauses=proof['clauses'])))
            negative={-lit for row in proof['clauses'] for lit in row if lit<0}
            record['sign_structure']=dict(negative_variables=len(negative),
                                          negative_occurrences=sum(lit<0 for row in proof['clauses'] for lit in row))
            if getattr(spec,'family','cnf')=='exact-one':
                r=len(negative);m=len(proof['clauses'])
                record['positive_image']=dict(variables=spec.nvars+(r+2 if r else 0),
                    clauses=m+(r+1 if r else 0),literals=3*(m+(r+1 if r else 0)))
                record['positive_image_scope']='Exact size of existing complement-wire conversion; no positive-only optimum claim.'
        records.append(record)
        return proof

    def solve(key,spec,source,initial=None):
        result=synthesize_exact(spec,initial=initial,max_nodes=1_000_000,seconds=10)
        if result['status'] not in ('minimum','infeasible'):
            raise RuntimeError(f'bounded portfolio case remains unresolved: {key}')
        return add(key,result['certificate'],source)

    def other_contract(key,basis,source,contract,factor=1):
        p=(derive_contract(basis,contract,factor) if 'clauses' in basis else
           derive_infeasibility(basis,contract,factor))
        return add(key,p,source)

    for source in ('or-gate','xor-gate'):
        prefix=source.split('-')[0]
        for h in range(3):
            key=f'{prefix}/exact-one/h{h}'
            d=solve(key+'/decision',make_spec(source,family='exact-one',auxiliary=h,contract='decision'),source)
            other_contract(key+'/exact',d,source,'exact')
            for q in range(2,(1<<h)+1):
                other_contract(key+f'/uniform-{q}',d,source,'uniform',q)
        rows=(exact_one_or(1,2,3,4,5,6) if source=='or-gate'
              else ((1,4,5),(2,4,6),(-3,5,6)))
        spec=make_spec(source,family='exact-one',auxiliary=3,contract='decision')
        global_min=add(f'bounds/{prefix}-exact-one-all-helpers',certify_column_minimum(spec,rows),source,asset=True)
        d=add(f'{prefix}/exact-one/h3/decision',global_min,source)
        other_contract(f'{prefix}/exact-one/h3/exact',d,source,'exact')
        for q in range(2,9):
            solve(f'{prefix}/exact-one/h3/uniform-{q}',replace(spec,contract='uniform',factor=q),source)
        padded=replace(spec,auxiliary=4,contract='uniform',factor=2)
        add(f'{prefix}/exact-one/h4/uniform-2',specialize_minimum(global_min,padded),source)

    # A complete witness-column bound proves the local constraint optimum
    # across all helper counts; actual emitted gadgets keep their small size.
    or_spec=make_spec('or-gate',family='nae',auxiliary=1,reference_mode='anchored',contract='decision')
    or_nae_global=add('bounds/or-nae-all-helpers',certify_column_minimum(or_spec,nae_or(1,2,3,4)),'or-gate',asset=True)
    xor_rows=((-1,2,5),(-1,2,-6),(-1,-3,-6),(-1,-4,-6),
              (-2,3,6),(-2,4,6),(-3,-4,-5),(-3,-4,-6))
    xor_spec=make_spec('xor-gate',family='nae',auxiliary=3,reference_mode='anchored',contract='decision')
    xor_nae_global=add('bounds/xor-nae-all-helpers',certify_column_minimum(xor_spec,xor_rows),'xor-gate',asset=True)

    for source in ('or-gate','xor-gate'):
        prefix=source.split('-')[0]
        for h in range(1,4):
            key=f'{prefix}/nae/h{h}'
            spec=make_spec(source,family='nae',auxiliary=h,reference_mode='anchored',contract='decision')
            if source=='or-gate':
                d=add(key+'/anchored-decision',specialize_minimum(or_nae_global,spec),source)
            elif h==3:
                d=add(key+'/anchored-decision',xor_nae_global,source)
            else:
                d=solve(key+'/anchored-decision',spec,source)
            if 'clauses' not in d:
                exact=other_contract(key+'/anchored-exact',d,source,'exact')
            else:
                try:
                    exact=other_contract(key+'/anchored-exact',d,source,'exact')
                except ValueError:
                    exact=solve(key+'/anchored-exact',replace(spec,contract='exact'),source)
            anchored={1:exact}
            for q in range(2,spec.capacity+1):
                if 'clauses' not in d:
                    p=other_contract(key+f'/anchored-uniform-{q}',d,source,'uniform',q)
                else:
                    try:
                        p=other_contract(key+f'/anchored-uniform-{q}',d,source,'uniform',q)
                    except ValueError:
                        p=solve(key+f'/anchored-uniform-{q}',replace(spec,contract='uniform',factor=q),source)
                anchored[q]=p
            raw_d=(lift_reference(d) if 'clauses' in d else lift_reference_infeasibility(d))
            add(key+'/raw-decision',raw_d,source)
            for q in range(1,(1<<h)+1):
                if q%2:
                    p=symmetry_obstruction(replace(spec,reference_mode='free',contract='uniform',factor=q))
                else:
                    base=anchored[q//2]
                    p=lift_reference(base) if 'clauses' in base else lift_reference_infeasibility(base)
                add(key+f'/raw-uniform-{q}',p,source)
            raw_exact=symmetry_obstruction(replace(spec,reference_mode='free',contract='exact'))
            add(key+'/raw-exact',raw_exact,source)
        if source=='xor-gate':
            padded=replace(xor_spec,auxiliary=4,contract='uniform',factor=2)
            add('xor/nae/h4/anchored-uniform-2',specialize_minimum(xor_nae_global,padded),source)
        for h in range(4):
            spec=make_spec(source,family='nae',auxiliary=h,contract='decision')
            d=add(f'{prefix}/nae-projection/h{h}/decision',symmetry_obstruction(spec),source)
            other_contract(f'{prefix}/nae-projection/h{h}/exact',d,source,'exact')

    # Signed boundary substitution proves AND from OR, preserving every cost
    # and counting interface. No AND optimization or helper search is repeated.
    for record in list(records):
        if record['source']=='or-gate':
            key='and'+record['id'][2:]
            add(key,relabel_boundary(proofs[record['id']],(0,1,2),7),'and-gate')

    # Strengthen the original OR4 exact clause bound to every helper count.
    upper=json.loads((ROOT/'results/optimality/or4_exact.json').read_text())['certificate']
    spec=load_spec(upper['specification']);exclusions=[]
    for h in range(3):
        p=certify_exclusion(replace(spec,auxiliary=h),3)
        add(f'bounds/or4-h{h}-below-four',p,'or4',asset=True);exclusions.append(p)
    global_or4=add('bounds/or4-all-helpers',count_cube_minimum(upper,exclusions),'or4',asset=True)
    add('or4/cnf/exact',global_or4,'or4')
    decision=json.loads((ROOT/'results/optimality/or4_decision.json').read_text())['certificate']
    add('or4/cnf/decision',support_minimum(decision),'or4')
    divided=replace(spec,auxiliary=2,contract='uniform',factor=2)
    add('or4/cnf/uniform-2',certify(divided,upper['clauses'],prove_literals=True),'or4')

    # Every actual count-increasing algorithm has a same-source exact view.
    for r in records:
        if r.get('strict_count_increase'):
            exact=next(c for c in records if c['source_relation']==r['source_relation']
                       and c.get('observed_counting')=='exact' and c['contract']=='exact')
            r['same_source_exact_comparator']=exact['id']

    # Known frontiers compare compatible target witness domains. A fixed
    # reference is a separately named target relation, not a raw-count alias.
    frontiers=[]
    groups=sorted({(r['source'],r['family'],r['reference_mode']=='anchored') for r in records})
    for source,family,anchored in groups:
        available=[r for r in records if r['status']=='minimum' and
                   (r['source'],r['family'],r['reference_mode']=='anchored')==(source,family,anchored)]
        for track in ('decision','exact','division','recoverable'):
            eligible=[r for r in available if track=='decision' or
                      (track=='exact' and r['observed_counting']=='exact') or
                      (track=='division' and r['observed_counting']=='uniform') or
                      (track=='recoverable' and r['observed_counting'] in ('exact','uniform'))]
            eligible.sort(key=lambda r:({'exact':0,'uniform':1,'decision':2}[r['contract']],r['id']))
            def vector(r):
                return tuple(r['size'][k] for k in ('variables','clauses','literals'))
            kept=[]
            for r in eligible:
                v=vector(r)
                if any(all(a<=b for a,b in zip(vector(c),v)) and
                       (vector(c)!=v or (c['observed_counting']=='exact' and r['observed_counting']!='exact'))
                       for c in eligible):
                    continue
                if not any(vector(c)==v and c['physical_gadget_sha256']==r['physical_gadget_sha256'] for c in kept):
                    kept.append(r)
            exact_available=[r for r in available if r['observed_counting']=='exact']
            recommended=[r['id'] for r in kept if track!='division' or not any(
                all(a<=b for a,b in zip(vector(e),vector(r))) for e in exact_available)]
            frontiers.append(dict(source=source,family=family,anchored_target=anchored,track=track,
                                  objective_coordinates=['variables','clauses','literals'],
                                  profiles=[r['id'] for r in kept],
                                  recommended_profiles=recommended,
                                  scope='Nondominated certified known constructions in this surveyed target interface; see individual all-helper bounds.'))
    summary=dict(schema_version=1,scope='Boolean gate projection/reference interfaces, not whole NP reductions.',
                 profiles=records,proof_assets=assets,known_frontiers=frontiers,
                 status_counts=dict(Counter(r['status'] for r in records)),
                 reused_proofs=sum('basis' in proofs[r['id']] or r['proof_kind']=='nae_symmetry_obstruction_v1'
                                  for r in records),
                 source_problems=len(registry()['frontier']['implemented_problem_ids']),whole_square_globally_optimal=False,
                 factor_one_alias='exact',
                 memory=memory,peak_job_commit_bytes=peak_memory())
    (folder/'index.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in summary.items() if k not in ('profiles','proof_assets','known_frontiers')},indent=2))
    print('profile records',len(records),'assets',len(assets),'frontier groups',len(frontiers))


if __name__=='__main__':
    main()
