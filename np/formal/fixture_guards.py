"""Reject selected corruptions of an independently checked JSONL run."""
import json


def reject_corruptions(output, checker, mutants):
    lines = output.splitlines()
    rows = [json.loads(line) for line in lines]
    rejected = []
    for name, select, mutate in mutants:
        index = next((i for i, row in enumerate(rows) if select(row)), None)
        if index is None:
            raise RuntimeError('missing corruption test fixture: '+name)
        changed = lines.copy()
        if mutate is None:
            del changed[index]
        else:
            row = json.loads(lines[index])
            mutate(row)
            changed[index] = json.dumps(row)
        try:
            checker('\n'.join(changed))
        except AssertionError:
            rejected.append(name)
        else:
            raise AssertionError('fixture checker accepted corruption: '+name)
    return rejected
