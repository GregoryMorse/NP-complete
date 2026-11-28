"""Regenerate the reusable numeric-bridge boundary inventory."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.testing.numeric_ilp import cases


def main():
    data = dict(schema_version=1, cases=cases())
    (ROOT / 'fixtures/numeric').mkdir(exist_ok=True)
    (ROOT / 'fixtures/numeric/ilp_bridges.json').write_text(json.dumps(data, indent=2) + '\n', encoding='utf-8')
    print('Numeric bridge cases:', len(data['cases']))


if __name__ == '__main__':
    main()
