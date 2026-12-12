"""Extend the ordinary parsimonious backbone through rank 12."""
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]


def main():
    path=ROOT/'reductions.json';data=json.loads(path.read_text(encoding='utf-8'))
    entries=[r for r in data['implementations'] if not r.get('set_family')]
    def add(identifier,source,target,function,**options):
        entries.append(dict(id=identifier,source=source,target=target,function=function,options=options,
                            counting='bijective',status='tested',direct=True,set_family=True,
                            witness_argument_recorded=True,boundary_tests_passed=True,counting_tests_passed=True,
                            evidence='SET_COVER.md; tests/test_set_cover.py',optimality_status='baseline_not_literature_optimality_audited'))
    for kind in ('set-cover','hitting-set'):
        add('SC01-'+kind,kind,'hitting-set' if kind=='set-cover' else 'set-cover','set_duality')
        add('SC02-'+kind,kind,'binary-ilp','set_to_ilp',compact=True)
        add('SC03-'+kind,'vertex-cover',kind,'vertex_cover_to_set',target_id=kind)
    data['implementations']=entries
    data['frontier'].update(implemented_k=12,finite_counting_checks_k=12,next_problem='graph-coloring')
    path.write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    print('Registered',len(entries),'primitive variants')


if __name__=='__main__':main()
