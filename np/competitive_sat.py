"""Run proof-producing CDCL on DIMACS, optionally with arithmetic lemmas."""

import argparse
import math
import os
from dataclasses import dataclass
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory
from time import monotonic

from .model import Assignment, CNF
from .preprocessing.arithmetic import ArithmeticLemmas, arithmetic_lemmas
from .preprocessing.lookahead import lookahead_lemmas
from .preprocessing.matching import MatchingLemmas, matching_lemmas


@dataclass(frozen=True)
class SATResult:
    status: str
    model: Assignment | None
    arithmetic: ArithmeticLemmas
    lookahead_clauses: tuple[tuple[int, ...], ...] = ()
    conflicts: int | None = None
    matching: MatchingLemmas = MatchingLemmas()


def read_dimacs(lines):
    header = None
    clauses = []
    pending = []
    for line in lines:
        fields = line.split()
        if not fields or fields[0] == "c":
            continue
        if fields[0] == "%":
            break
        if fields[0] == "p":
            if header is not None or len(fields) != 4 or fields[1] != "cnf":
                raise ValueError("expected a single 'p cnf <variables> <clauses>' header")
            header = int(fields[2]), int(fields[3])
            if min(header) < 0:
                raise ValueError("negative DIMACS header count")
            continue
        if header is None:
            raise ValueError("clause before the DIMACS header")
        for token in fields:
            literal = int(token)
            if literal == 0:
                clauses.append(tuple(pending))
                pending.clear()
            else:
                pending.append(literal)
    if header is None or pending or header[1] != len(clauses):
        raise ValueError("DIMACS header, clause count, or terminator is incomplete")
    return CNF(header[0], tuple(clauses))


def _dimacs_row(clause):
    return " ".join([*(str(literal) for literal in clause), "0"]) + "\n"


def write_dimacs(stream, problem, additions=()):
    stream.write(f"p cnf {problem.nvars} {len(problem.clauses) + len(additions)}\n")
    for rows in (problem.clauses, additions):
        for clause in rows:
            stream.write(_dimacs_row(clause))


def _read_result(problem, output, code):
    expected = {0: "UNKNOWN", 10: "SATISFIABLE", 20: "UNSATISFIABLE"}.get(code)
    statuses = []
    model = {}
    done = False
    for line in output.splitlines():
        fields = line.split()
        if fields[:1] == ["s"]:
            statuses.append(" ".join(fields[1:]))
        if fields[:1] != ["v"]:
            continue
        if expected != "SATISFIABLE" or done:
            raise RuntimeError("unexpected CDCL model output")
        for index, field in enumerate(fields[1:], 2):
            literal = int(field)
            if literal == 0:
                if index != len(fields):
                    raise RuntimeError("literals after the CDCL model terminator")
                done = True
                break
            bit = abs(literal)
            if bit > problem.nvars or model.setdefault(bit, literal > 0) != (literal > 0):
                raise RuntimeError("contradictory or out-of-range CDCL model")
    if expected is None or statuses != [expected]:
        raise RuntimeError(f"CDCL exit code {code} disagrees with its reported status {statuses}")
    if expected != "SATISFIABLE":
        return expected, None
    assignment = tuple(model.get(bit, False) for bit in range(1, problem.nvars + 1))
    if not done or not problem.accepts(assignment):
        raise RuntimeError("CDCL model fails the original formula")
    return expected, assignment


def verify_drat(checker, instance, proof, *, timeout=None):
    """Check a text proof with DRAT-trim, including its trivial-UNSAT exit convention."""
    result = subprocess.run(
        [os.fspath(checker), os.fspath(instance), os.fspath(proof)], capture_output=True,
        text=True, encoding="utf-8", errors="replace", timeout=timeout,
    )
    lines = result.stdout.splitlines()
    trivial = result.returncode == 1 and "c trivial UNSAT" in lines
    if "s VERIFIED" not in lines or (result.returncode and not trivial):
        raise RuntimeError(f"DRAT proof failed verification. {result.stdout}\n{result.stderr}")


def _publish_proof(destination, proof, phases):
    if not proof.is_file() or not proof.stat().st_size:
        raise RuntimeError("UNSAT backend did not produce the requested proof")
    temporary = None
    try:
        with NamedTemporaryFile(mode="wb", dir=destination.parent, delete=False) as joined:
            temporary = Path(joined.name)
            for additions, solver_clauses in phases:
                for clause in additions:
                    joined.write(_dimacs_row(clause).encode("ascii"))
                retained = set(solver_clauses)
                for clause in additions:
                    if clause not in retained:
                        joined.write(b"d " + _dimacs_row(clause).encode("ascii"))
            with proof.open("rb") as source:
                shutil.copyfileobj(source, joined)
        os.replace(temporary, destination)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


def solve(
    problem: CNF, *, cadical="cadical", arithmetic=False, gaussian=False,
    lookahead=0, matching=False, matching_paths=False, extended_preprocessing=False, timeout=None, proof_path=None,
    collect_statistics=False,
):
    """Return a verified SAT model or the CDCL verdict and an optional text DRAT proof."""
    if timeout is not None and (not math.isfinite(timeout) or timeout <= 0):
        raise ValueError("timeout must be finite and positive")
    start = monotonic()
    lemmas = (arithmetic_lemmas(problem, local=arithmetic, gaussian=gaussian)
              if arithmetic or gaussian else ArithmeticLemmas((), ()))
    arithmetic_clauses = lemmas.solver_clauses
    lookahead_clauses = ()
    if lookahead:
        strengthened = CNF(problem.nvars, problem.clauses + arithmetic_clauses)
        lookahead_clauses = lookahead_lemmas(strengthened, depth=lookahead)
    solver_clauses = arithmetic_clauses + lookahead_clauses
    match = MatchingLemmas()
    if matching or matching_paths:
        strengthened = CNF(problem.nvars, problem.clauses + solver_clauses)
        match = matching_lemmas(strengthened, max_path_steps=200_000 if matching_paths else 0)
        solver_clauses += match.solver_clauses
    with TemporaryDirectory(prefix="np-cdcl-") as directory:
        work = Path(directory)
        instance = work / "input.cnf"
        proof = work / "backend.drat"
        with instance.open("w", encoding="ascii", newline="\n") as stream:
            write_dimacs(stream, problem, solver_clauses)
        command = [os.fspath(cadical), "--stats" if collect_statistics else "-q"]
        if extended_preprocessing:
            command.extend(("--block", "--cover", "--condition"))
        if proof_path is not None:
            command.append("--no-binary")
        command.append(str(instance))
        if proof_path is not None:
            command.append(str(proof))
        remaining = None if timeout is None else timeout - (monotonic() - start)
        if remaining is not None and remaining <= 0:
            return SATResult("UNKNOWN", None, lemmas, lookahead_clauses, matching=match)
        try:
            result = subprocess.run(
                command, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=remaining
            )
        except subprocess.TimeoutExpired:
            return SATResult("UNKNOWN", None, lemmas, lookahead_clauses, matching=match)
        if result.returncode not in (0, 10, 20):
            raise RuntimeError(f"CDCL failed with code {result.returncode}. {result.stderr.strip()}")
        status, assignment = _read_result(problem, result.stdout, result.returncode)
        conflicts = None
        if collect_statistics:
            conflict_count = re.search(r"^c *conflicts: +([0-9]+).*per second", result.stdout, re.MULTILINE)
            if conflict_count:
                conflicts = int(conflict_count[1])
        if status == "UNSATISFIABLE" and proof_path is not None:
            # CaDiCaL can leave the trace empty when the empty clause was input.
            if () in problem.clauses or () in solver_clauses:
                proof.write_bytes(b"0\n")
            phases = ((lemmas.additions, arithmetic_clauses),
                      (lookahead_clauses, lookahead_clauses),
                      (match.additions, match.solver_clauses))
            _publish_proof(Path(proof_path), proof, phases)
    return SATResult(status, assignment, lemmas, lookahead_clauses, conflicts, match)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="DIMACS CNF")
    parser.add_argument("--cadical", default="cadical", help="path to the CaDiCaL executable")
    parser.add_argument("--arithmetic", action="store_true", help="learn certified short arithmetic relations")
    parser.add_argument("--gaussian", action="store_true", help="run certified sparse parity elimination")
    parser.add_argument("--lookahead", type=int, choices=(1, 2), default=0,
                        help="run certified probing with this assumption depth")
    parser.add_argument("--matching", action="store_true", help="learn certified Hall deductions from assignments")
    parser.add_argument("--matching-paths", action="store_true",
                        help="enable matching and recover mutexes through binary implication paths")
    parser.add_argument("--extended-preprocessing", action="store_true",
                        help="enable CaDiCaL's blocked, covered and globally blocked clause elimination")
    parser.add_argument("--proof", type=Path, help="write a text DRAT proof on UNSAT")
    parser.add_argument("--timeout", type=float, help="seconds for preparation and CDCL search")
    args = parser.parse_args(argv)
    try:
        if args.proof is not None and args.proof.resolve() == args.input.resolve():
            raise ValueError("proof and input paths must be different")
        with args.input.open(encoding="utf-8-sig") as stream:
            problem = read_dimacs(stream)
        result = solve(
            problem, cadical=args.cadical, arithmetic=args.arithmetic, gaussian=args.gaussian,
            lookahead=args.lookahead, matching=args.matching, matching_paths=args.matching_paths,
            extended_preprocessing=args.extended_preprocessing,
            timeout=args.timeout, proof_path=args.proof,
        )
    except (OSError, ValueError, RuntimeError) as error:
        print(error, file=sys.stderr)
        return 1
    if args.arithmetic or args.gaussian:
        stats = result.arithmetic
        print(
            f"c xor relations {stats.xor_relations} parity links {stats.parity_links} "
            f"full adders {stats.full_adders} Gaussian rows {stats.gaussian_rows} "
            f"search clauses {len(stats.solver_clauses)} "
            f"arithmetic proof additions {len(stats.additions)}"
        )
    if args.lookahead:
        print(f"c look-ahead clauses {len(result.lookahead_clauses)}")
    if args.matching or args.matching_paths:
        match = result.matching
        print(f"c assignment rows {match.rows} columns {match.columns} "
              f"unsupported edges {match.unsupported} largest Hall set {match.largest_hall} "
              f"skipped certificates {match.skipped} matching proof additions {len(match.additions)} "
              f"path mutexes {match.path_mutexes}")
    print(f"s {result.status}")
    if result.model is not None:
        for start in range(0, len(result.model), 64):
            literals = [
                str(index if value else -index)
                for index, value in enumerate(result.model[start:start + 64], start + 1)
            ]
            print("v " + " ".join(literals))
        print("v 0")
    return {"SATISFIABLE": 10, "UNSATISFIABLE": 20, "UNKNOWN": 0}[result.status]


if __name__ == "__main__":
    raise SystemExit(main())
