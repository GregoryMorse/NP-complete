"""Refresh deterministic seeded-row inputs and optionally retain checked Lean examples."""
import argparse
import json
from pathlib import Path

from np.testing.seeded_rows import cases


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--examples-from', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    (root/'fixtures/circuits/seeded_rows.json').write_text(
        json.dumps(dict(schema_version=1, cases=cases()), indent=2)+'\n', encoding='utf-8')
    if args.examples_from:
        from np.formal.check_seeded_rows import check_fixtures, sample_records, reject_corruptions
        text = args.examples_from.read_text(encoding='utf-8')
        stats = check_fixtures(text)
        samples = sample_records(text)
        guards = reject_corruptions(samples)
        (root/'formal/seeded_row_examples.json').write_text(json.dumps(samples, indent=2)+'\n', encoding='utf-8')
        print(json.dumps(dict(stats, rejected_corruptions=guards), indent=2))


if __name__ == '__main__':
    main()
