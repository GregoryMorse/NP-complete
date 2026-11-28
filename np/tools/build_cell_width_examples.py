"""Validate a complete Lean emission, then retain small replayable examples."""
import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
sys.path.insert(0, str(ROOT/'formal'))
from check_cell_widths import check_examples, check_fixtures, sample_records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('emission', type=Path, help='JSONL emitted by CellWidthFixtures.lean')
    args = parser.parse_args()
    output = args.emission.read_text(encoding='utf-8')
    stats = check_fixtures(output)
    examples = sample_records(output)
    guards = check_examples(examples)
    (ROOT/'formal/cell_width_examples.json').write_text(json.dumps(examples, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(successful=True, finite_checks=stats, rejected_corruptions=len(guards)), indent=2))


if __name__ == '__main__':
    main()
