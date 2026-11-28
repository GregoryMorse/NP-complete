"""Regenerate the deterministic shared numeric normalization fixture library."""
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT.parent))
from np.testing.sum_normalization import cases


def main():
    destination=ROOT/'fixtures/numeric/sum_normalization.json'
    destination.write_text(json.dumps(dict(schema_version=1,cases=cases()),indent=2)+'\n',encoding='utf-8')
    print(f'Recorded {len(cases())} normalization profiles')


if __name__=='__main__':main()
