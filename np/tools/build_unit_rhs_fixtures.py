"""Generate the reusable signed-equality boundary inventory."""
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.testing.linear_equality import cases


def main():
    target=ROOT/'fixtures/numeric/unit_rhs.json'
    target.write_text(json.dumps(dict(schema_version=1,cases=cases()),indent=2)+'\n',encoding='utf-8')
    print('Wrote',len(cases()),'signed equality cases')


if __name__=='__main__':main()
