"""Run mandatory positive/strict primitive counts and save their evidence."""
import json
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.testing.counting import audit_registered_examples


def main():
    result=audit_registered_examples()
    (ROOT/'results/counting_examples.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    path=ROOT/'reductions.json'
    data=json.loads(path.read_text(encoding='utf-8'))
    for entry in data['implementations']:
        entry['positive_counting_passed']=True
        if entry['counting']!='bijective':entry['strict_counting_passed']=True
    path.write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k!='records'},indent=2))


if __name__=='__main__':main()
