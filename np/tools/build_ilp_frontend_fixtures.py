"""Regenerate the circuit-specific mixed-ILP inventory."""
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.testing.ilp_frontend import cases


def main():
    inventory=cases();path=ROOT/'fixtures/circuits/ilp_frontend.json'
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(dict(schema_version=1,cases=inventory),indent=2)+'\n',encoding='utf-8')
    print('Mixed ILP cases:',len(inventory),'cost-only:',sum(c['scope']=='cost' for c in inventory))


if __name__=='__main__':main()
