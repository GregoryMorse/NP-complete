# Atlas 1.2

## What improved

With CaDiCaL fixed, 1.2 verified **13 of 20** new inputs versus
**11 of 20** for the frozen Atlas 1.1. Both solved the same seven SAT
cases. The two additional UNSAT proofs account for all of the solve
difference. The three stock engines and 1.1 timed out on both inputs.

| Case | Route | Solve | LRAT check | Additions | Bytes |
|---|---|---:|---:|---:|---:|
| Count pairs on 41 points, `58eaf620` | Modular sweep | 46.79 ms | 185.16 ms | 193,851 | 9,020,566 |
| Exam scheduling, `5d8b4774` | Grouped choices | 55.25 ms | 41.30 ms | 42,401 | 1,753,225 |

Times come from the original Atlas 1.2 + CaDiCaL runs. All three 1.2
configurations emitted identical proof hashes on each input.
[Regenerating each proof](confirm.py) recovered the same bytes by
SHA-256 and passed independent LRAT checking. The [replay records](confirmed.json)
also show how the scheduler compressed 40 choices per demand to
20 groups and used a 21-row Hall witness.

[All 140 results](RESULTS.md) compare three untouched backends.
Atlas + AE led this pilot at 14/20. Its one extra solve was school
timetabling, also solved by AE on its own. Atlas + Kissat and Atlas +
CaDiCaL verified the same 13. The small panel, repeated families,
single seed and short cutoff limit generalization. In particular, the
study cannot establish the best default backend. The only previous-release
control used CaDiCaL.

## Separate post-run finding

The frozen controller timed out on `32e344a5`, as did all other arms.
A later one-second diagnostic with the same frontend and the explicit
`--parity-core` switch verified UNSAT in **8.23 ms** plus 19.33 ms to
check 9,456 LRAT additions. The file has 576 units and 7,596 ternaries.
The recovered odd dependency contains 882 equations. This is a separate
experiment on a retired input. It has no effect on the table or PAR-2.

### Automatic replay in 1.2.1

The [frozen 1.2 commit](https://github.com/GregoryMorse/NP-complete/commit/f78e3ddeef236b9258625a3a00292c8744d3e1ea)
preserves the scored code. The subsequent frontend tries the extra
parity pass automatically when units and complete ternary XOR tables
together cover the entire input. It needs both types, the default
graph and table scans, at most 8,192 variables and at most 100,000
clauses. The graph scan's existing filters still apply. The broader
`--parity-core` mode remains opt-in.

On this one retired Lights Out case the [automatic replay](automatic.json)
generated the identical proof in 8.10 ms under the usual 150 ms cap.
Independent checking took 18.15 ms. This result is unscored. With the
expanded input in the cache and the checker installed, run
`python3 -m np.benchmarks.atlas12.automatic PATH_TO_FRONTEND` to repeat it.

## Development checks

The [seven targeted cases](retired12.json) come from the 1.1 panel.
These are unscored frontend tests using normal controller time limits
and a 1.8 GB job cap. They are selected examples, not a rescore of the
60-input panel.

| Case | Route | Solve | Independent check | Additions |
|---|---|---:|---:|---:|
| Count pairs on 25 points | Modular sweep | 8.96 ms | 33.25 ms | 45,403 |
| Count pairs on 33 points | Modular sweep | 16.33 ms | 67.62 ms | 102,347 |
| Count triples on 19 points | Modular sweep | 127.24 ms | 226.36 ms | 247,308 |
| Clique colouring, 25 vertices and 7 colours | Streaming projection | 59.57 ms | 110.33 ms | 134,615 |
| Channel routing, 40 slots | Early clique-Hall | 33.35 ms | 157.17 ms | 231,440 |
| Exam scheduling, 23 rows | Grouped choices | 38.46 ms | 36.89 ms | 42,401 |
| Lights Out, `28dcc411` | XOR model | 8.05 ms | 7.68 ms | Model |

The channel case only needed an earlier scan of the same dense
conflict graph. Despite the word *totalizer* in its name, the SAT
Lights Out input consists of 2,077 complete ternary XOR tables and 625
units. The recovered system has rank 2,702. The solver now inserts
units in the field system and checks the resulting model on every
original clause.

[Proof design and cost formulas](../../native_sat/PROOFS.md#atlas-12-modular-counting)
cover the modular sweep, streaming projection, grouped choices and
semantic upper bounds. The [Lean module](../../formal/NPFormal/ModularSweep.lean)
checks the arithmetic and logical invariants. Executable proofs are
validated separately. The [counter tests](../../tests/test_native_counting.py)
exercise Sinz and forward totalizer encodings with varying capacities,
signed permutations and missing constraints. No benchmark gain is
attributed to that path. General weighted cutting planes, division,
arbitrary counter reconstruction and overlapping-action symmetry
compilation remain open.

## Frozen protocol

[Selection](panel.py) uses the pinned 2025 and 2026 GBD metadata
snapshots from the earlier panels. It excludes Main 2025 and the
earlier 44-, 80- and 60-input Main 2026 panels by GBD ID and
isomorphism hash. [The manifest](selection.json) lists the additional
family exclusions. A deterministic hash order and balanced quotas gave
10 SAT and 10 UNSAT cases from 11 previously seen labels.

Both Linux hosts produced [the same freeze](freeze.json) before any
new CNF download. The 1.1 control used the exact 1.1 frontend,
rewrite executable and Python controller from commit `fcdf264`.
The stock engines and checkers use the same pinned source releases
as before. Their binaries were rebuilt with a common build-root
mapping and match across the two hosts. Their hashes differ from the
old 1.1 panel. Every arm that needs a given engine or checker uses
the same binary in this pilot.

[The runner](run.py) reuses the 1.1 worker and 0.8 cgroup checks.
Each host received ten inputs and ran all seven arms for each in
deterministic shuffled order with seed zero. A solver has 60 seconds
including dispatch and proof assembly. Certificates have a separate
300 seconds. A missing or unverified answer costs 120 seconds. Jobs
ran on distinct physical cores, with at most ten lanes per 251 GiB
host, 12 billion bytes per lane and no swap. Both hosts had at least
232 GiB available before the run. The controller sends applied rewrites
to CaDiCaL and uses the selected backend on untouched inputs. The AE
worker uses an isolated executable substitution behind the Kissat CLI.

## Reproduction

From the repository root, reproduce the report offline with

```sh
python -m np.benchmarks.atlas12.report
python -m unittest np.benchmarks.atlas12.test_evidence
```

[Receipts](receipts.json) identify the original two archives by hash.
[Input lock 0](inputs0.json) and [input lock 1](inputs1.json) record
compressed and expanded hashes. For a new run keep a separate checkout
and keep its records separate from the archived measurements.

Follow the [1.1 build instructions](../atlas11/README.md#reproduction)
using a 1.1 checkout for the three control files in `np/tmp/atlas11/`.
Use GCC 11.5.0, Python 3.12.7 and `SOURCE_DATE_EPOCH=1797552000`.
Use `-ffile-prefix-map=$PWD=/atlas` for the five reference and checker
binaries. In the 1.2 checkout run `python3 -m np.benchmarks.atlas12.panel lock i`
then `python3 -m np.benchmarks.atlas12.run i` for shard i, 0 or 1,
with delegated systemd cgroups. A changed build needs its own freeze.
The unscored commands are `python3 -m np.benchmarks.atlas12.retired`
and `python3 -m np.benchmarks.atlas12.confirm i`. The latter reads
the original worker output path and cached CNFs.
For native tests use `python -m unittest np.tests.test_native_counting`.
From `np/formal`, run `lake build NPFormal.ModularSweep`.
