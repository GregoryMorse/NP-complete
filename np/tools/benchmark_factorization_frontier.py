"""Measure low-prefix states and check shared deductions across multiplier encodings."""

import argparse
from dataclasses import asdict
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from np.competitive_sat import solve, verify_drat, write_dimacs
from np.encodings.factorization import factorization_cnf
from np.encodings.ntt import MAX_NTT_LENGTH
from np.factorization_carries import carry_units, factor_bits, probe_carries, probe_product_bounds
from np.factorization_frontier import measure_cut, prefix_units, viable_prefixes
from np.factorization_joins import factor_join_deductions
from np.factorization_windows import MAX_WINDOW_COLUMNS, additional_window_clauses, factor_window_deductions, scan_column_pairs
from np.model import CNF


def _timed_solve(formula, left, right, number, cadical, timeout):
    start = monotonic()
    result = solve(formula, cadical=cadical, timeout=timeout, collect_statistics=True)
    seconds = monotonic() - start
    if result.status == "UNSATISFIABLE":
        raise RuntimeError("a planted factorization was rejected")
    if result.model is not None:
        a, b = (sum(int(result.model[wire - 1]) << i for i, wire in enumerate(word))
                for word in (left, right))
        if a * b != number:
            raise RuntimeError("factorization witness fails integer multiplication")
    return dict(status=result.status, conflicts=result.conflicts, seconds=round(seconds, 4))


def _opposite_deductions(base, deductions):
    """Use functional violation flags to require at least one false deduction."""
    if () in deductions:
        return base
    flags, clauses = [], []
    nvars = base.nvars
    for row in deductions:
        if len(row) == 1:
            flags.append(-row[0])
            continue
        nvars += 1
        flags.append(nvars)
        clauses.extend((-nvars, -lit) for lit in row)
        clauses.append((nvars, *row))
    return CNF(nvars, base.clauses + tuple(clauses) + (tuple(flags),))


def _join_profiles(number, widths, columns, assumptions, limits, include_root):
    for guard in ((), assumptions) if include_root else (assumptions,):
        start = monotonic()
        result = factor_join_deductions(number, *widths, columns=columns, assumptions=guard, **limits)
        yield result, guard, round(monotonic() - start, 6)


def compare_encodings(
    number, widths, cut, cadical, checker, timeout, *,
    encodings=("carry-save", "karatsuba", "ntt"), carry_filter=False, carry_probes=0, window_columns=0,
    window_only_stricter=False, join_columns=0, join_assumptions=(), join_limits=None, join_with_root=False,
):
    start = monotonic()
    radix, states = viable_prefixes(number, *widths, cut, carry_filter=carry_filter)
    left = tuple(range(1, widths[0] + 1))
    right = tuple(range(widths[0] + 1, sum(widths) + 1))
    units = prefix_units(radix, states, left[:cut], right[:cut])
    if carry_probes:
        units = tuple(dict.fromkeys(units + carry_units(number, left, right, max_probes=carry_probes)))
    windows = factor_window_deductions(number, *widths, columns=window_columns).clauses if window_columns else ()
    if window_only_stricter:
        windows = additional_window_clauses(number, widths, windows)
    deductions = tuple(dict.fromkeys(units + windows))
    joins = ()
    if join_columns:
        profiles = _join_profiles(number, widths, join_columns, join_assumptions, join_limits or {}, join_with_root)
        joins = tuple(dict.fromkeys(clause for result, _, _ in profiles for clause in result.clauses))
    combined = tuple(dict.fromkeys(deductions + joins))
    deduction_seconds = monotonic() - start
    rows = []
    with TemporaryDirectory(prefix="np-frontier-") as directory:
        source = Path(directory) / "negated-implication.cnf"
        proof = Path(directory) / "negated-implication.drat"
        for encoding in encodings:
            start = monotonic()
            base, left, right = factorization_cnf(number, *widths, encoding=encoding)
            encoding_seconds = monotonic() - start
            baseline = _timed_solve(base, left, right, number, cadical, timeout)
            parity_units = ((left[0],), (right[0],))
            parity = _timed_solve(CNF(base.nvars, base.clauses + parity_units), left, right,
                                  number, cadical, timeout)
            augmented = baseline
            if units == parity_units:
                augmented = parity
            elif units:
                augmented = _timed_solve(CNF(base.nvars, base.clauses + units), left, right,
                                         number, cadical, timeout)
            with_windows = augmented
            if deductions != units:
                with_windows = _timed_solve(CNF(base.nvars, base.clauses + deductions), left, right,
                                            number, cadical, timeout)
            with_joins = with_windows
            if combined != deductions:
                with_joins = _timed_solve(CNF(base.nvars, base.clauses + combined), left, right,
                                          number, cadical, timeout)
            proof_status, proof_size = None, None
            if combined:
                contrary = _opposite_deductions(base, combined)
                with source.open("w", encoding="ascii", newline="\n") as stream:
                    write_dimacs(stream, contrary)
                result = solve(contrary, cadical=cadical, proof_path=proof, timeout=timeout)
                if result.status == "SATISFIABLE":
                    raise RuntimeError(f"deduction fails in the {encoding} baseline")
                proof_status = result.status
                if result.status == "UNSATISFIABLE":
                    try:
                        verify_drat(checker, source, proof, timeout=timeout)
                    except subprocess.TimeoutExpired:
                        proof_status = "CHECK_TIMEOUT"
                    else:
                        proof_status = "VERIFIED"
                        proof_size = proof.stat().st_size
            row = dict(encoding=encoding, variables=base.nvars, clauses=len(base.clauses),
                       encoding_seconds=round(encoding_seconds, 4),
                       deduction_seconds=round(deduction_seconds, 4),
                       shared_units=units, baseline=baseline, oddness_only=parity, with_units=augmented,
                       implication_proof=proof_status, proof_bytes=proof_size)
            if window_columns:
                row.update(window_clauses=windows, with_windows=with_windows)
            if join_columns:
                row.update(join_clauses=joins, with_joins=with_joins)
            rows.append(row)
    return rows


def _synthetic_prime(width, random):
    """Generate a reproducible prime using trial division or Pocklington's criterion."""
    if width <= 12:
        candidates = [value for value in range((1 << (width - 1)) | 1, 1 << width, 2)
                      if all(value % d for d in range(3, isqrt(value) + 1, 2))]
        return random.choice(candidates)
    q = _synthetic_prime(width // 2 + 2, random)
    step = 2 * q
    lower = ((1 << (width - 1)) - 1 + step - 1) // step
    upper = ((1 << width) - 2) // step
    for _ in range(10_000):
        k = random.randint(lower, upper)
        number = step * k + 1
        # q is proved prime and q**2 > number by the chosen widths.
        if pow(2, number - 1, number) == 1 and gcd(pow(2, 2 * k, number) - 1, number) == 1:
            return number
    raise RuntimeError("synthetic prime generation reached its candidate budget")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--factors", nargs=2, type=int, help="explicit odd factors, default 11 and 19")
    inputs.add_argument("--synthetic-width", type=int, help="bit width of each reproducibly generated prime")
    parser.add_argument("--seed", type=int, default=5839)
    parser.add_argument("--cut", type=int, default=3, help="measure all cuts through this width")
    parser.add_argument("--max-oracle-trials", type=int, default=65_536)
    parser.add_argument("--cadical", type=Path)
    parser.add_argument("--checker", type=Path)
    parser.add_argument("--encoding", choices=("schoolbook", "carry-save", "karatsuba", "ntt", "division"),
                        action="append", help="select an encoding for native comparison, repeatable")
    parser.add_argument("--timeout", type=float, default=20)
    parser.add_argument("--carry-filter", action="store_true", help="check partial-product carries at the last cut")
    parser.add_argument("--carry-probes", type=int, default=0, help="number of operand bits to probe")
    parser.add_argument("--window-columns", type=int, default=0,
                        help="learn correlated arithmetic clauses from windows of this width")
    parser.add_argument("--only-stricter-windows", action="store_true",
                        help="retain window clauses beyond independent-column probing")
    parser.add_argument("--column-pair-scan", action="store_true",
                        help="scan every adjacent column pair by path dynamic programming")
    parser.add_argument("--join-columns", type=int, default=0, help="join adjacent windows of this width")
    parser.add_argument("--join-assume", type=int, action="append", default=[],
                        help="condition join deductions on a signed operand literal, repeatable")
    parser.add_argument("--join-with-root", action="store_true",
                        help="include a root join pass before the guarded pass")
    parser.add_argument("--join-budget", nargs=3, type=int, metavar=("BOUNDARIES", "ANCHORS", "PROJECTIONS"),
                        help="override the default join limits of 8 boundaries, 2 anchors and 128 projections")
    args = parser.parse_args()
    a, b = args.factors or (11, 19)
    if args.synthetic_width is not None:
        if args.synthetic_width < 3:
            parser.error("distinct synthetic primes need at least three bits")
        random = Random(args.seed)
        a = _synthetic_prime(args.synthetic_width, random)
        b = a
        while a == b:
            b = _synthetic_prime(args.synthetic_width, random)
    if min(a, b) <= 0 or not (a & b & 1):
        parser.error("both factors must be positive and odd")
    if bool(args.cadical) != bool(args.checker):
        parser.error("provide both native tools to run the encoding comparison")
    widths = a.bit_length(), b.bit_length()
    encodings = args.encoding or ("carry-save", "karatsuba", "ntt")
    if args.cadical and "ntt" in encodings and sum(widths) - 1 > MAX_NTT_LENGTH:
        parser.error("operand widths exceed the NTT limit for native comparison")
    if not 0 <= args.cut <= min(widths) or args.cut > 17 or args.max_oracle_trials < 0:
        parser.error("cut must fit both widths and be at most 17, with a nonnegative oracle budget")
    if args.carry_probes < 0:
        parser.error("carry probe budget must be nonnegative")
    if args.window_columns and args.window_columns < 2:
        parser.error("window width must be at least two")
    if args.only_stricter_windows and not args.window_columns:
        parser.error("--only-stricter-windows requires --window-columns")
    if not 0 <= args.join_columns <= MAX_WINDOW_COLUMNS or (args.join_assume and not args.join_columns):
        parser.error("choose a join width from one to eight columns when using --join-assume")
    if any(not 1 <= abs(lit) <= sum(widths) for lit in args.join_assume):
        parser.error("--join-assume must name a signed primary operand literal")
    if args.join_with_root and not args.join_assume:
        parser.error("--join-with-root requires --join-assume")
    if args.join_budget and (not args.join_columns or min(args.join_budget) < 0):
        parser.error("--join-budget requires a join width and nonnegative limits")
    join_limits = (dict(zip(("max_boundaries", "max_anchors", "max_projections"), args.join_budget, strict=True))
                   if args.join_budget else {})
    number = a * b
    report = dict(product=number, operand_widths=widths, timeout=args.timeout, cuts=[
        measure_cut(number, *widths, cut, max_trials=args.max_oracle_trials) for cut in range(args.cut + 1)
    ])
    report["product_bits"] = number.bit_length()
    if args.synthetic_width is not None:
        report["synthetic_seed"] = args.seed
    if args.carry_filter:
        start = monotonic()
        radix, filtered = viable_prefixes(number, *widths, args.cut, carry_filter=True)
        report["carry_filter"] = dict(cut=args.cut, surviving_prefixes=len(filtered),
                                     seconds=round(monotonic() - start, 6))
        if not any((state.left_low, state.right_low) == (a % radix, b % radix)
                   for state in filtered):
            raise RuntimeError("carry filter rejected the known factor prefix")
    if args.carry_probes:
        domains = tuple(factor_bits(number, width) for width in widths)
        start = monotonic()
        intervals = probe_product_bounds(number, *domains, max_probes=args.carry_probes)
        report["interval_probes"] = dict(probes=intervals.probes, feasible=intervals.feasible,
                                        fixed=intervals.fixed, seconds=round(monotonic() - start, 6))
        start = monotonic()
        probes = probe_carries(number, *domains, max_probes=args.carry_probes)
        report["carry_probes"] = dict(probes=probes.probes, feasible=probes.feasible, fixed=probes.fixed,
                                     additional_fixed=[bit for bit in probes.fixed if bit not in intervals.fixed],
                                     seconds=round(monotonic() - start, 6))
        factors = a, b
        for result in (intervals, probes):
            if not result.feasible or any(bool(factors[side] >> i & 1) != value
                                          for side, i, value in result.fixed):
                raise RuntimeError("operand probe rejected a known factor")
    if args.window_columns or args.join_columns:
        model = tuple(bool(value >> i & 1) for value, width in zip((a, b), widths, strict=True)
                      for i in range(width))
    if args.window_columns:
        start = monotonic()
        windows = factor_window_deductions(number, *widths, columns=args.window_columns)
        seconds = monotonic() - start
        if not CNF(sum(widths), windows.clauses).accepts(model):
            raise RuntimeError("window clause rejected a known factor")
        report["carry_windows"] = dict(examined_windows=windows.examined_windows,
                                      checked_assignments=windows.checked_assignments,
                                      clauses=windows.clauses,
                                      additional_clauses=additional_window_clauses(
                                          number, widths, windows.clauses),
                                      seconds=round(seconds, 6))
    if args.column_pair_scan:
        start = monotonic()
        pair_scan = scan_column_pairs(number, *(factor_bits(number, width) for width in widths))
        if not pair_scan.feasible:
            raise RuntimeError("column-pair scan rejected the known product")
        report["column_pairs"] = dict(examined=pair_scan.examined, tightened=pair_scan.tightened,
                                      excluded_totals=pair_scan.excluded_totals,
                                      seconds=round(monotonic() - start, 6))
    if args.join_columns:
        for joins, guard, seconds in _join_profiles(number, widths, args.join_columns, args.join_assume,
                                                  join_limits, args.join_with_root):
            if not CNF(sum(widths), joins.clauses).accepts(model):
                raise RuntimeError("join clause rejected a known factor")
            key = "root_carry_joins" if args.join_with_root and not guard else "carry_joins"
            report[key] = dict(asdict(joins), assumptions=guard, limits=join_limits, seconds=seconds)
    if args.cadical:
        report["encodings"] = compare_encodings(
            number, widths, args.cut, args.cadical, args.checker, args.timeout,
            encodings=encodings, carry_filter=args.carry_filter, carry_probes=args.carry_probes,
            window_columns=args.window_columns, window_only_stricter=args.only_stricter_windows,
            join_columns=args.join_columns, join_assumptions=args.join_assume, join_limits=join_limits,
            join_with_root=args.join_with_root,
        )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
