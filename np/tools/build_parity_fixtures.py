"""Regenerate the deterministic parity-cell and ordinary CNF restriction inventory."""
import json
import argparse
from pathlib import Path
from np.testing.parity_slices import sum_cases, slice_cases


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--examples-from', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    data = dict(schema_version=1, sum_cases=sum_cases(), slice_cases=slice_cases())
    (root/'fixtures/circuits/parity_slices.json').write_text(json.dumps(data, indent=2)+'\n', encoding='utf-8')
    print(len(data['sum_cases']), 'sum cases;', len(data['slice_cases']), 'restriction cases')
    if args.examples_from:
        from np.formal.check_parity_slices import check_fixtures, sample_records, reject_corruptions
        text = args.examples_from.read_text(encoding='utf-8')
        stats = check_fixtures(text)
        examples = sample_records(text)
        rejected = reject_corruptions(examples)
        (root/'formal/parity_examples.json').write_text(json.dumps(examples, indent=2)+'\n', encoding='utf-8')
        print(json.dumps(dict(stats=stats, rejected_corruptions=rejected), indent=2))


if __name__ == '__main__':
    main()
