# Atlas 0.8 • adaptive signed block selection

On the [held-out comparison](RESULTS.md), Atlas verified **8/44** cases,
CaDiCaL 5, Kissat 9 and AE-Kissat-MAB 10. Atlas saved 413.12 summed
PAR-2 seconds relative to CaDiCaL. AE had the lowest total. There were
32 verified solver results and 144 solver timeouts in 176 trials, with
no memory kills, checker timeouts or invalid outputs.

## What changed the score

Every Atlas win over stock CaDiCaL came from a structural path. Times
include the controller and proof assembly. Verification is separate.

| Family | Route | Result | Solve | Check | Other solvers that verified |
|---|---|---|---:|---:|---|
| lights-out | Factored parity | SAT | 10.1 ms | 10.8 ms | None |
| sudoku-php | Hall | UNSAT | 30.5 ms | 37.6 ms | None |
| register-allocation | Hall | UNSAT | 8.4 ms | 11.7 ms | Kissat, AE |
| clique-formulas | Partial sort and CDCL | UNSAT | 403.4 ms | 238.9 ms | Kissat, AE |

The loss was `ntil`. Discovery hit its cap after the structural miss.
Atlas spent 146 ms before running the unchanged backend and timed out.
CaDiCaL finished in 54.48 s. The measured preprocessing cost alone
cannot account for the difference. There was no repeated timing study
on that case. In all, 14 discovery attempts hit their cap. The single
applied rewrite came from the existing group proposer, not the new
slice search. The experiment provides no real-family win for that
detector yet.

### Did renaming alone help the clique case?

The compiler discovered ten blocks of 45 coordinates in
`clique_n5_k10.sanitized.cnf.xz`. It retained two passes at full key
width, with 17 exchanges, 98,719 touched clauses and 232,537 LRAT
additions. The backend received 21,232 clauses instead of 20,035.

After scoring, a [separate control](control.py) matched the entire
multiset of remapped input clauses and removed only the 1,197 order
clauses. Both versions use the same remapped clause sequence and
variable range. On seeds 0–2 with a ten-second **backend** budget,
ordered runs finished in 93–101 ms and verified against the original
CNF. All three relabel-only runs timed out. The [six observations](control.json)
support a benefit from the constraints on this case. They are excluded
from the held-out totals.

After the run we regenerated all four hits. Each of the three LRAT
files matched its timed SHA-256 exactly. The SAT log hashes the full
answer stream including timing comments. The [replay helper](replay.py)
checks the regenerated model against the original CNF and compares only
the assignment lines to a separately recorded post-run digest. All
three repeat assignments agreed. The original timed assignment lines
were not separately archived.

## Development experiment

The [0.7 study](../atlas07/README.md) suggested that a single coordinate
suffices on the retired relativized pigeonhole input. The [adaptive
compiler](../../native_sat/rewrite/CHAIN.md#adaptive-partial-selection)
selects that coordinate without a family name or instance ID. It chooses
six complete passes within a 120,000 touched-clause budget. The 279 swaps
move all ten variables of each block, touch 118,575 original clauses with
repetition, and leave five adjacent bounds and 44 bounds from the sixth
block to the remaining tail. The backend has 6,359 variable IDs and
5,754 clauses. The selected width is one.

| Same retired case | Full 0.7 | Adaptive 0.8 |
|---|---:|---:|
| Swaps | 1,225 | 279 |
| Prefix additions | 1,654,295 | 262,411 |
| Prefix bytes | 112,544,632 | 16,881,496 |
| Median solve and assembly, three seeds | 1.186 s | 0.266 s |
| Median independent check | 1.307 s | 0.220 s |

The exact prefix shrank by 84.1% in additions and 85.0% in bytes. Timing
comparisons span separate runs. Each of the three automatic trials verified
the same full proof. The two requests for Kissat switched to CaDiCaL for
LRAT. Four and five one-bit passes and five full-width passes also verified
at seed zero. These controls do not establish minimality. The archived
[46,472-byte suffix](relativized-pigeon-hole.suffix.lrat) plus a regenerated
prefix suffice to replay the original refutation.

The [standalone discovery census](final-census.json) allowed six seconds per
process, outside the short controller budget. It recovered the same three
groups out of 20 as 0.7. On ordinary pigeonhole and FPGA routing the chosen
keys stay full-width. The automatic controller solves both with the earlier
Hall pass. The new slice propagation detects signed colour columns of a
five-cycle after relabelling in [synthetic tests](../../tests/test_native_adaptive.py).
There is no new real-family hit in this census. The [38 development
trials](final-retired.json) use a three-second overall limit and include
targeted controls. They are separate from the held-out comparison.

## Controller

1. Run `atlas-front` for up to 150 ms. Its Hall, parity, nonlinear,
   XOR-ordering and support paths can finish with an original-input
   certificate. Give it up to four seconds on dense inputs with m ≥ 64n
   and ≥90% binary-looking lines in a header sample of 128–512 lines.
2. On a miss, run signed block discovery with a 90 ms limit. Only a
   verified plan can open a further 1,500 ms proof emission window. Skip
   rewrites above two million clauses or variables or 1.2 million literals.
3. On success use CaDiCaL for LRAT, remap proof IDs or project the model.
   A cap or miss sends the original file to the requested stock backend.
   All stages share one overall deadline. No pause and resume, prefix
   injection, or portfolio switch during CDCL.

## Frozen panel

[GBD Main 2026](https://benchmark-database.de/?context=cnf&track=main_2026)
provided the metadata. [Selection code](panel.py) compares two pinned
400-row snapshots and excludes every Main 2025 GBD ID, isohash and
family label. It also excludes two label variants, five cryptographic
or factoring families and cases with unknown results. It chooses one case
per remaining label, preferring SAT in mixed families and resolving ties
by a seeded hash. The [44 selections](selection.json) comprise 20 SAT
and 24 UNSAT. The guarantee covers these identifiers and labels. Related
generators can share structure under different names. The experiment
held out the CNFs and solver performance, with reference classes known
at selection time. This panel is now retired.

The [freeze](freeze.json) pins selection, code, binaries and settings
before fetching any selected CNFs. Each host checked the same build and
locked its [first](inputs0.json) or [second](inputs1.json) half by
compressed and decompressed SHA-256. All four engines ran on the same
host per case. The [runner](run.py) shuffles engine order per case,
with one trial each at solver seed zero. The two [raw](results0.json)
[logs](results1.json) record CPU, timestamps, case, stages, verification
digests, solve time, checker time and memory. Hosts used different AMD
EPYC processors. Per-host concurrency, a single seed and different
backend proof formats limit timing comparisons. These are sample totals,
not estimates of competition rank.

Each host had 251 GiB RAM and an initial load below one. Ten low-priority
jobs on distinct physical cores each had a hard 12,000,000,000-byte
cgroup limit with swap disabled. The combined cap was below half of RAM
on each host. A 60 s trial includes subprogram startup, solving and proof
assembly. Models are checked against the original CNF. Refutations use
`lrat-check` for Atlas and CaDiCaL, `drat-trim` for Kissat and AE, under a
separate 300 s checking limit. The benchmark keeps hashes of checked
certificates and discards the large per-job working files. The suffix
above is a separate, replayable development example.

## Reproduction

Run from the repository root. The first three build commands and the
rewrite command are sufficient to use the controller with CaDiCaL.
The runner also needs the two reference engines.

```sh
python -m np.native_sat.build --fetch --dependencies-only
python -m np.native_sat.build --frontend-only
python -m np.native_sat.rewrite.build
python -m np.native_sat.rewrite.run input.cnf --mode auto --proof answer.lrat
python -m np.benchmarks.atlas08.replay --fetch
python -m np.benchmarks.atlas08.replay --panel 0 --fetch
python -m np.benchmarks.atlas08.replay --panel 1 --fetch
python -m np.benchmarks.blind25.build --fetch
python -m unittest np.tests.test_native_adaptive np.benchmarks.atlas08.test_evidence
python -m np.benchmarks.atlas08.report
```

For the retired cases, run `python -m np.benchmarks.atlas06.cases`, then
`python -m np.benchmarks.atlas08.census` and `python -m np.benchmarks.atlas08.retired`.
The [formal module](../../formal/NPFormal/PartialSelection.lean) builds
with `lake build NPFormal.PartialSelection` in `np/formal`. It covers
order semantics and exchange counts under the symmetry hypothesis.
The native search and proof emitter are tested separately.

To rerun the panel, use clean Linux work caches and a systemd user
session with delegated cgroup v2 memory control. Run
`python3 -m np.benchmarks.atlas08.panel lock 0` followed by
`python3 -m np.benchmarks.atlas08.run start 0` for shard zero, and
likewise with 1 on the other host. New logs go into `np/tmp/blind25`.
The runner rejects builds that differ from the original digests.
For a different toolchain, use a separate checkout with the archived
freeze moved aside and generate a new local manifest with
`python3 -m np.benchmarks.atlas08.run freeze` before fetching cases.
Keep that reproduction separate from this record. After shard 1 is complete,
run `python3 -m np.benchmarks.atlas08.control` with the original build to
repeat the matched clique comparison. It requires the seed-zero proof
digest to match the shard record.
