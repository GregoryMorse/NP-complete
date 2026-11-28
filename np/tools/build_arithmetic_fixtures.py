"""Write the reusable circuit inventory; generation is separate from checking."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.testing.arithmetic_circuits import cases


def main():
    inventory = cases()
    path = ROOT/'fixtures/circuits/arithmetic_circuits.json'
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(dict(schema_version=1,cases=inventory),indent=2)+'\n',encoding='utf-8')
    from collections import Counter
    print('Arithmetic circuit cases:',len(inventory),dict(Counter(c['kind'] for c in inventory)),
          dict(Counter(c['target_mode'] for c in inventory)))


if __name__ == '__main__':main()
