"""Register the reviewed ranks 6--10 constructor families (no search at import)."""
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]


def main():
    path=ROOT/'reductions.json';data=json.loads(path.read_text(encoding='utf-8'))
    previous={r['id']:r for r in data['implementations'] if r.get('classic_family')}
    entries=[r for r in data['implementations'] if not r.get('classic_family')]
    def add(identifier,source,target,function,**options):
        entries.append(dict(id=identifier,source=source,target=target,function=function,options=options,
                            counting='bijective',status='tested',direct=True,classic_family=True,
                            witness_argument_recorded=True,boundary_tests_passed=True,counting_tests_passed=True,
                            evidence='CLASSIC.md; tests/test_classic.py',optimality_status='baseline_not_literature_optimality_audited'))
        for key in ('positive_fixture','positive_counting_passed','parameter_formula_id','parameter_formula_file'):
            if key in previous.get(identifier,{}):entries[-1][key]=previous[identifier][key]
        if function=='subset_to_ilp':
            entries[-1].update(preferred_positive_fixture=source+'/prefix-suboptimal',
                evidence='CHECKED_MASKS.md; SUBSET_POLARITY.md; tests/test_checked_masks.py; tests/test_ilp_polarity.py; fixtures/ilp_polarity.json',
                optimality_status='scoped_boolean_polarity_frontiers_not_unrestricted_reduction_optimality')
        if function=='ilp_to_cnf':
            entries[-1].update(evidence='ILP_CNF.md; MODULAR_ILP.md; tests/test_ilp_frontend.py; tests/test_weighted_rows.py; tests/test_classic.py',
                optimality_status='modular_seeded_reference_dominance_and_single_clause_minima_not_unrestricted_formula_optimality',
                preferred_positive_fixture='binary-ilp/wide-clause')
    for source in ('sat','3sat'):add('L01-'+source,source,'binary-ilp','cnf_to_ilp',source_id=source)
    for target in ('sat','3sat'):add('L02-'+target,'binary-ilp',target,'ilp_to_cnf',width_three=target=='3sat',encoding='clausal')
    add('L02P-sat','binary-ilp','sat','ilp_to_cnf',width_three=True,encoding='clausal',target_id='sat')
    kinds=('vertex-cover','independent-set','clique')
    for source in kinds:
        for target in kinds:
            if source!=target:add('V01-'+source+'-'+target,source,target,'subset_duality',target_id=target)
        for target in ('sat','3sat'):add('V02-'+source+'-'+target,source,target,'subset_to_cnf',width_three=target=='3sat')
        add('V03-'+source,source,'binary-ilp','subset_to_ilp',encoding='payload',mask_strategy='checked-greedy')
        add('V03U-'+source,source,'binary-ilp','subset_to_ilp',encoding='unit-rhs',mask_strategy='checked-greedy')
    add('S01','3sat','independent-set','threecnf_to_independent_set')
    add('X01','3sat','exact-cover','threecnf_to_exact_cover')
    for target in ('sat','3sat'):
        for encoding in ('auto','direct','counter'):
            add('X02-'+target+('' if encoding=='auto' else '-'+encoding),'exact-cover',target,'exact_cover_to_cnf',width_three=target=='3sat',encoding=encoding)
    add('X03','exact-cover','binary-ilp','exact_cover_to_ilp')
    data['implementations']=entries
    if data['frontier']['implemented_k']<10:
        data['frontier'].update(implemented_k=10,finite_counting_checks_k=10,next_problem='set-cover')
    path.write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    print('Registered',len(entries),'variants')


if __name__=='__main__':main()
