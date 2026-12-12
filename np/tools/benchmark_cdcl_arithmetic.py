"""Compare one native solver with and without certified arithmetic lemmas."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from np.circuits import CircuitCNF
from np.competitive_sat import solve, verify_drat, write_dimacs
from np.encodings.factorization import factorization_cnf
from np.encodings.multiplication import emit_product

ENCODINGS = ("schoolbook", "karatsuba", "carry-save", "ntt")
VARIANTS = {
    "baseline": {},
    "arithmetic": {"arithmetic": True},
    "gaussian": {"gaussian": True},
    "lookahead": {"lookahead": 1},
    "double-lookahead": {"lookahead": 2},
    "combined": {"arithmetic": True, "gaussian": True, "lookahead": 2},
}


def cases(a, b, *, encodings=ENCODINGS[:2], factor_only=False, residue_bits=0):
    widths = a.bit_length(), b.bit_length()
    for mode in encodings:
        for bits in (0, residue_bits) if residue_bits else (0,):
            formula, _, _ = factorization_cnf(a * b, *widths, encoding=mode, residue_bits=bits)
            suffix = f"-residue-{bits}" if bits else ""
            yield f"factor-{mode}{suffix}", formula, "SATISFIABLE"
    if factor_only:
        return
    left = tuple(range(1, widths[0] + 1))
    right = tuple(range(widths[0] + 1, sum(widths) + 1))
    circuit = CircuitCNF(sum(widths))
    schoolbook = emit_product(circuit, left, right, encoding="schoolbook")
    karatsuba = emit_product(circuit, left, right, encoding="karatsuba")
    circuit.clause(tuple(circuit.xor_gate(x, y) for x, y in zip(schoolbook, karatsuba, strict=True)))
    yield "multiplier-equivalence", circuit.finish(), "UNSATISFIABLE"


def run(
    cadical, checker, a, b, timeout, extended_preprocessing=False, *,
    encodings=ENCODINGS[:2], variants=("baseline", "arithmetic"), factor_only=False, residue_bits=0,
):
    rows = []
    with TemporaryDirectory(prefix="np-multiplier-") as temporary:
        work = Path(temporary)
        for case, formula, expected in cases(
            a, b, encodings=encodings, factor_only=factor_only, residue_bits=residue_bits,
        ):
            source = work / f"{case}.cnf"
            if expected == "UNSATISFIABLE":
                with source.open("w", encoding="ascii", newline="\n") as stream:
                    write_dimacs(stream, formula)
            for variant in variants:
                proof = work / f"{case}-{variant}.drat"
                start = monotonic()
                result = solve(
                    formula, cadical=cadical, extended_preprocessing=extended_preprocessing,
                    timeout=timeout, proof_path=None if factor_only else proof, **VARIANTS[variant],
                )
                seconds = monotonic() - start
                if result.status not in (expected, "UNKNOWN"):
                    raise RuntimeError(f"wrong result for {case}: {result.status}")
                check_seconds = None
                if result.status == "SATISFIABLE":
                    split = a.bit_length()
                    left = sum(int(value) << i for i, value in enumerate(result.model[:split]))
                    right = sum(int(value) << i for i, value in enumerate(result.model[split:split + b.bit_length()]))
                    if left * right != a * b:
                        raise RuntimeError(f"factor verification failed for {case}")
                if result.status == "UNSATISFIABLE":
                    start = monotonic()
                    verify_drat(checker, source, proof, timeout=timeout)
                    check_seconds = monotonic() - start
                rows.append(dict(
                    case=case, variant=variant, arithmetic=bool(VARIANTS[variant].get("arithmetic")),
                    status=result.status,
                    variables=formula.nvars, clauses=len(formula.clauses),
                    detected_adders=result.arithmetic.full_adders,
                    parity_links=result.arithmetic.parity_links,
                    gaussian_rows=result.arithmetic.gaussian_rows,
                    lookahead_clauses=len(result.lookahead_clauses),
                    added_clauses=len(result.arithmetic.solver_clauses),
                    arithmetic_proof_additions=len(result.arithmetic.additions),
                    seconds=round(seconds, 4),
                    proof_bytes=proof.stat().st_size if proof.exists() else None,
                    check_seconds=round(check_seconds, 4) if check_seconds is not None else None,
                ))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cadical", required=True, type=Path)
    parser.add_argument("--checker", type=Path, help="DRAT-trim executable")
    parser.add_argument("--factors", nargs=2, type=int, default=(19, 23))
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--extended-preprocessing", action="store_true")
    parser.add_argument("--factor-only", action="store_true", help="skip equivalence and proof logging")
    parser.add_argument("--encoding", choices=ENCODINGS, action="append", help="factor encoding, repeatable")
    parser.add_argument("--variant", choices=VARIANTS, action="append", help="solver profile, repeatable")
    parser.add_argument("--residue-bits", type=int, default=0, help="also test low-residue clauses")
    args = parser.parse_args()
    a, b = args.factors
    if min(a, b) < 2:
        parser.error("both factors must be at least two")
    if not args.factor_only and args.checker is None:
        parser.error("--checker is required for equivalence proofs")
    if not 0 <= args.residue_bits <= min(a.bit_length(), b.bit_length(), 8):
        parser.error("--residue-bits must fit both operands and be at most eight")
    rows = run(
        args.cadical, args.checker, a, b, args.timeout, args.extended_preprocessing,
        encodings=args.encoding or ENCODINGS[:2], variants=args.variant or ("baseline", "arithmetic"),
        factor_only=args.factor_only, residue_bits=args.residue_bits,
    )
    print(json.dumps({
        "operand_widths": [a.bit_length(), b.bit_length()], "product": a * b,
        "timeout": args.timeout, "extended_preprocessing": args.extended_preprocessing, "runs": rows,
    }, indent=2))


if __name__ == "__main__":
    main()
