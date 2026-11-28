"""Regenerate counted clausal-row and mixed arithmetic boundary fixtures."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.classic import BinaryILP, brute_witnesses, signed_bits
from np.testing.fixtures import encode_instance


def main():
    specifications = [
        ('weighted-empty-true', 0, (), (), 1),
        ('weighted-empty-false', 0, ((),), (-1,), 0),
        ('weighted-free', 5, (), (), 32),
        ('weighted-zero-vacuous', 3, ((0,0,0),), (0,), 8),
        ('weighted-zero-impossible', 3, ((0,0,0),), (-1,), 0),
        ('weighted-unit-positive', 3, ((-4,0,0),), (-1,), 4),
        ('weighted-unit-negative', 3, ((4,0,0),), (3,), 4),
        ('weighted-light-support', 3, ((100,1,0),), (1,), 4),
        ('weighted-or-three', 3, ((-1,-1,-1),), (-1,), 7),
        ('wide-clause', 5, ((-1,-1,-1,-1,0),), (-1,), 30),
        ('weighted-general', 3, ((1,1,1),), (1,), 4),
        ('weighted-contradiction', 2, ((1,0),(-1,0)), (0,-1), 0),
        ('weighted-duplicate', 3, ((1,1,0),(1,1,0),(0,0,0)), (1,1,0), 6),
        ('weighted-wide-unit', 3, ((1<<127,1,0),), (1,), 4),
        ('weighted-mixed', 4, ((-1,-1,-1,-1),(1,1,1,0),(0,0,0,0)), (-1,1,0), 7),
    ]
    rows=[]
    for role,n,matrix,rhs,expected in specifications:
        p=BinaryILP(n,matrix,rhs,signed_bits(a for row in matrix for a in row),signed_bits(rhs))
        actual=sum(1 for _ in brute_witnesses(p))
        if actual!=expected:
            raise AssertionError((role,actual,expected))
        rows.append(dict(id='binary-ilp/'+role,problem='binary-ilp',instance=encode_instance(p),
            expected_count=expected,roles=[role],categories=['positive' if expected else 'negative','regression','weighted-row'],
            provenance=dict(kind='project-derived',description='Complete Boolean-word count for a signed weighted-row boundary; no external exercise text copied.')))
    path=ROOT/'fixtures/weighted_rows.json'
    path.write_text(json.dumps(dict(schema_version=1,family='linear',cases=rows),indent=2)+'\n',encoding='utf-8')
    print('Wrote',len(rows),'counted reusable weighted-row cases')


if __name__=='__main__':main()
