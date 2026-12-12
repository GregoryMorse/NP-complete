"""Measure certified matching preprocessing on assignment formulas."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from np.circuits import CircuitCNF
from np.competitive_sat import solve, verify_drat, write_dimacs


def assignment_cnf(domains, *, sequential=False):
    """One choice per row and at most one active choice per column."""
    rows = []
    columns = defaultdict(list)
    next_var = 1
    for domain in domains:
        choices = []
        for column in sorted(set(domain)):
            choices.append(next_var)
            columns[column].append(next_var)
            next_var += 1
        rows.append(tuple(choices))
    circuit = CircuitCNF(next_var - 1, constant=False)

    def at_most_one(choices):
        if sequential and len(choices) > 2:
            previous = choices[0]
            for index, choice in enumerate(choices[1:], 1):
                circuit.clause((-previous, -choice))
                if index + 1 < len(choices):
                    previous = circuit.or_gate((previous, choice))
        else:
            for a, b in combinations(choices, 2):
                circuit.clause((-a, -b))

    for row in rows:
        circuit.clause(row)
        at_most_one(row)
    for choices in columns.values():
        at_most_one(choices)
    return circuit.finish()


def run(holes, cadical, checker, timeout, *, sequential=False):
    regular_rows = (range(holes),) * holes
    cases = (
        ("pigeonhole", assignment_cnf(regular_rows + (range(holes),), sequential=sequential), "UNSATISFIABLE"),
        ("extra-slot", assignment_cnf(regular_rows + (range(holes + 1),), sequential=sequential), "SATISFIABLE"),
    )
    results = []
    with TemporaryDirectory(prefix="np-matching-") as directory:
        source = Path(directory) / "instance.cnf"
        for case, formula, expected in cases:
            with source.open("w", encoding="ascii", newline="\n") as stream:
                write_dimacs(stream, formula)
            for use_matching in (False, True):
                proof = Path(directory) / f"{case}-{use_matching}.drat"
                started = monotonic()
                answer = solve(formula, cadical=cadical, timeout=timeout, matching=use_matching,
                               matching_paths=use_matching and sequential,
                               collect_statistics=True, proof_path=proof if expected == "UNSATISFIABLE" else None)
                seconds = monotonic() - started
                if answer.status not in (expected, "UNKNOWN"):
                    raise RuntimeError(f"unexpected status for {case}: {answer.status}")
                if answer.status == "UNSATISFIABLE":
                    verify_drat(checker, source, proof, timeout=timeout)
                stats = answer.matching
                results.append(dict(case=case, matching=use_matching, status=answer.status,
                                    seconds=round(seconds, 4), conflicts=answer.conflicts,
                                    learned_clauses=len(stats.solver_clauses), proof_steps=len(stats.additions),
                                    unsupported=stats.unsupported, largest_hall=stats.largest_hall, skipped=stats.skipped,
                                    path_mutexes=stats.path_mutexes,
                                    proof_bytes=proof.stat().st_size if proof.exists() else None))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--holes", type=int, default=6)
    parser.add_argument("--cadical", required=True, type=Path)
    parser.add_argument("--checker", required=True, type=Path)
    parser.add_argument("--timeout", type=float, default=15)
    parser.add_argument("--sequential", action="store_true", help="use functional prefix counters for mutexes")
    args = parser.parse_args()
    if args.holes < 2:
        parser.error("choose at least two holes")
    print(json.dumps(run(args.holes, args.cadical, args.checker, args.timeout, sequential=args.sequential), indent=2))


if __name__ == "__main__":
    main()
