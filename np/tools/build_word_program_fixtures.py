"""Regenerate word inputs and retain examples only from fully checked Lean output."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent))
from np.testing.word_programs import cases


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--examples-from', type=Path)
    args = parser.parse_args()
    (ROOT/'fixtures/circuits/word_programs.json').write_text(
        json.dumps(dict(schema_version=1, cases=cases()), indent=2)+'\n', encoding='utf-8')
    if args.examples_from:
        from np.formal.check_word_programs import check_fixtures, sample_records, reject_corruptions
        text = args.examples_from.read_text(encoding='utf-8')
        stats = check_fixtures(text)
        examples = sample_records(text)
        rejected = reject_corruptions(examples)
        (ROOT/'formal/word_program_examples.json').write_text(json.dumps(examples, indent=2)+'\n', encoding='utf-8')
        print(json.dumps(dict(stats=stats, examples=len(examples), rejected_corruptions=rejected), indent=2))


if __name__ == '__main__':
    main()
