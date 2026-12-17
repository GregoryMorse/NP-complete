"""Exercise signed matching recovery on both frozen graph-isomorphism inputs."""
import json
from pathlib import Path

from np.benchmarks.blind25.data import cnf, locked, selection, sha
from np.preprocessing import double_matching


def rows(lines):
    current = []
    for line in lines:
        words = line.split()
        if not words or words[0] in (b"p",b"c"):
            continue
        if words[0]==b"%":
            break
        for word in words:
            value = int(word)
            if value:
                current.append(value)
            else:
                yield tuple(current)
                current.clear()
    if current:
        raise ValueError("incomplete clause")


def sample():
    ids = {x["gbd"] for x in selection()["instances"] if x["family"]=="graph-isomorphism"}
    records = []
    for r in locked():
        if r["gbd"] not in ids:
            continue
        path = cnf(r["gbd"])
        if sha(path)!=r["sha256"]:
            raise ValueError("changed input")
        with path.open("rb") as f:
            graph = double_matching.recover(r["n"],rows(f))
        record = dict(gbd=r["gbd"],sha256=r["sha256"],recognized=graph is not None)
        if graph:
            k = len(graph.cells)
            fiber = graph.fiber(tuple(range(k)))
            record.update(order=k,variables=fiber.formula.nvars,clauses=len(fiber.formula.clauses))
        records.append(record)
    return dict(script=sha(Path(__file__)),implementation=sha(Path(double_matching.__file__)),records=records)


if __name__=="__main__":
    print(json.dumps(sample(),indent=2))
