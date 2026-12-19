# Atlas 2.0

[Binary Hall and production proof I/O](BINARY_HALL.md) cover the direct
and difference-witness decoders and the checked 23-to-22 refutation.
The [six-arm pilot](panel/RESULTS.md) compares 1.3, the RR156 frontend
and 2.0 on 17 inputs from nine additional family labels. The three
versions solved the same seven inputs at fixed CaDiCaL.

The [three previously unused interval submissions](CHOICE.md) all
have independently verified component-Hall proofs. That study also
measures guarded learning on real choice problems and five CaDiCaL
memory configurations.

## Initial study on retired inputs

The [binary proof and live-search follow-up](LIVE.md) covers matched
DRAT and LRAT traces, page-cache advice and the experimental guarded
CaDiCaL driver. The following results establish the earlier controls.

All 20 interval-matching instances have a root Hall contradiction.
The automatic frontend emitted 20 independently checked LRAT proofs
in 19–98 ms per input. The [frozen evaluation](../atlas13/RESULTS.md)
had 140 solver timeouts in this family, seven configurations per case.

These are targeted follow-ups after reading the results. They leave the
original scores intact. The pilot above uses a separate input set.

## Interval matching

[The frontend](../../native_sat/frontend.cpp) now handles unequal choice
domains, including forced singletons, using connected components of
binary exclusions on signed choices. It checks every slot is a clique of
mutually exclusive literals with at most one literal from each row.
Rows themselves can have disjoint domains. The [proof description](../../native_sat/PROOFS.md)
gives the restrictions and per-pivot counts.

| Quantity | `18416a9a` | All 20 |
|---|---:|---:|
| Required rows | 84 | 82–85 |
| Recovered slots | 96 | 91–97 |
| Maximum matching | 83 | one short each |
| Rows / slots of deficient set | 66 / 65 | 36 / 35 to 66 / 65 |
| Frontend | 94.30 ms | 37.32 ms median |
| Independent LRAT check | 125.84 ms | 45.53 ms median |
| Proof additions | 93,580 | 752,669 total |
| Fresh variables | 3,733 | 36,690 total |
| Proof bytes | 5,612,555 | 42,643,833 total |

### Where the earlier recognizers lost the witness

* On `18416a9a`, 54,441 of 57,622 binaries constrain 2,527 choices.
  The other 3,181 binaries can all be satisfied using 41 pure outside
  literals. There are 1,414 occupied cells in the 66 × 65 witness.
  Every pair of these 66 rows shares some slot. The obstruction is
  in their combined neighbourhood. Across the family 17 deficient sets
  have at least one pair of disjoint rows.
* The old disjoint-domain matcher already admitted arbitrary slot degrees.
  Its row filter kept widths 3–64 and its ordinary proof route stopped at
  65 rows. This witness has 66. The separate incidence recognizer required
  degree two for its choice **variables**. The new pass sends verified
  exclusion components directly to the existing sparse contraction.
* In 17 instances, dropping just the unit demands leaves a matching for
  every remaining row. All 28 unit demands across the panel belong to
  the deficient sets. In the other three instances there are no units.

### How the diagnosis was checked

The [replay archive](interval.json) records original one-based clause IDs,
input references, proof hashes, sizes and times. The independent Python
[Hopcroft–Karp check](interval.py) compares a feasible matching with the
upper bound from alternating reachability. It also checks that pure
outside literals cover every unused binary in all 20 cases. A matching
therefore extends to a model by setting exactly the selected choices true
and satisfying the unused binaries with those outside literals. The C++
UNSAT proof only needs the forward implication.

We checked **1,032 single-clause deletions**. For each demand in each
deficient set, removing only that clause allowed a complete model.
Each model was evaluated on every original clause and falsified
exactly the removed one. Thus every listed demand is necessary with
all other clauses held fixed. This does not claim minimality of the
binary premises. [Model digests](models.json) hash the ordered records
`removed_ID positive_variable_IDs 0` with ascending positive IDs,
space separators and LF. Unlisted variables are false.

The frontend ran once per case on Linux with seed zero, the ordinary
automatic time allowance and no CDCL or rewrite fallback. Checking
used the frozen `lrat-check` on the original input. We measured the
frontend process including launch and writing the proof. Matching
diagnostics and checker time are separate. The [Lean lemmas](../../formal/NPFormal/ComponentHall.lean)
cover the abstract witness and sparse contraction. They do not verify
the extractor or LRAT output. [Small tests](../../tests/test_native_components.py)
include all 512 bipartite 3 × 3 graphs, signed shuffles, missing and
duplicate mutexes, irrelevant rows, wide rows and both proof formats.

## Hash table safety

The frozen 20-case family had **nine** stock CaDiCaL memory failures,
four timeouts and seven verified UNSAT answers. The two other stock
CaDiCaL memory failures were in profitable robust production. Stock AE
reported 14 UNSAT answers here, including three of those nine. All
14 hit the checker deadline. Stock Kissat reported 12, with 11 checker
timeouts and one checker memory failure. Across the 115 cases, stock
AE had 50 verified results and Atlas 1.3 + AE had 51.

### Replay on the same proof bytes

All three DRAT files were ASCII with deletions. The solver flags
included `--no-binary`. The [diagnostics](diagnostics.json) match each
regenerated proof's SHA-256 to the frozen archive. Each default
`drat-trim` run on these three had exceeded 600 s.

| Input | Engine | Proof bytes | Additions | Deletions | Forward check at 12 GB |
|---|---|---:|---:|---:|---|
| `08455b2e` | AE | 4,113,160,647 | 71,476,970 | 99,898,945 | 600 s timeout |
| `08455b2e` | Kissat | 4,050,291,828 | 73,729,812 | 99,388,710 | 600 s timeout |
| `5a72cb58` | AE | 9,394,462,654 | 161,063,084 | 222,242,545 | OOM at 481.14 s |

None of these DRAT checks earned verification. On `08455b2e`,
CaDiCaL's 1,328,544,409-byte LRAT trace matched its original hash and
verified in 22.66 s. This compares different proofs as well as different
checkers. It does not isolate a proof-format speedup or rule out other
DRAT checkers.

### CaDiCaL memory controls

GB uses decimal units. Each child process ran in a separate no-swap
cgroup. The limit covers charged file pages and other memory in addition
to anonymous pages. RSS below is peak child resident memory. Elapsed
times include process launch and termination. Each configuration ran
once, so small timing differences are descriptive only.

| Input | Cap | Proof mode | Peak RSS (GB) | Solver outcome |
|---|---:|---|---:|---|
| `08455b2e` | 12 | off | 6.586 | UNSAT reported, 178.36 s |
| `08455b2e` | 12 | LRAT | 6.825 | UNSAT verified separately, 193.03 s |
| `5a72cb58` | 12 | off | 11.962 | OOM at 164.90 s |
| `5a72cb58` | 12 | DRAT | 11.953 | OOM at 187.98 s |
| `5a72cb58` | 12 | LRAT | 11.960 | OOM at 156.74 s |
| `5a72cb58` | 20 | off | 12.572 | 300 s timeout |
| `5a72cb58` | 20 | LRAT | 13.085 | 300 s timeout |

Even the proof-free run exhausted the smaller limit. Extra memory
allowed both runs to continue but neither finished within the solver
budget. The larger LRAT run peaked at 18.106 GB of cgroup charges.
A next experiment should measure solver allocations and live clauses
separately from file cache and trace-writing overhead. For AE and
Kissat the priority is an independently checkable proof path that can
process the recorded volumes.

## Profitable robust production

[Two streaming passes](inspect.cpp) tested all literal pairs in candidate
rows until a missing exclusion was found. All widths were eligible.
Each explicit exact-one row of width at least three must have a binary
exclusion for every pair of its signed choices. Binary complementary
pairs are tabulated separately, counting both directions.

| Input | Variables | Clauses | Explicit rows ≥3 | Distinct variables covered | Binary EO clauses |
|---|---:|---:|---:|---:|---:|
| `1d42a7c3` | 9,433,754 | 56,921,324 | 0 | 0 | 99,200 |
| `ea5b47b3` | 7,886,458 | 47,612,060 | 200 | 600 | 83,554 |

Direct multi-choice coverage is at most 0.008% on these two inputs.
Look for implicit constraints and definitions before attempting
exact-one local search. These counts do not measure sequential or
auxiliary encodings, consequences of simplification or other families.

## Reproduction

Use a private Linux working tree with the [1.3 dependencies and data layout](../atlas13/LONG.md).
Keep the original [binary pins](../atlas13/long_freeze.json) for the
three solvers and two checkers. Only the 24 relevant inputs from
[shard 0](../atlas13/long_inputs0.json) and [shard 1](../atlas13/long_inputs1.json)
are needed under `np/tmp/blind25/inputs/<gbd>.cnf`. The programs check
the uncompressed digests. The proof experiments use user systemd
scopes, cgroup v2, dedicated CPU IDs 44–51 and 54–55 on the study host,
and tens of GB of scratch space. Adapt CPU IDs to the available host.
Use a fresh scratch tree for each replication. Completed probe JSON
files are reused within one run.

```sh
python3 -B -m np.native_sat.build --frontend-only
python3 -B -m np.benchmarks.atlas20.interval > interval.json
python3 -B -m np.benchmarks.atlas20.interval --deletions > models.json
python3 -B -m np.benchmarks.atlas20.probes
python3 -B -m np.benchmarks.atlas20.probes headroom
g++ -std=c++17 -O3 np/benchmarks/atlas20/inspect.cpp -o inspect
python3 -B -m np.benchmarks.atlas20.collect > diagnostics.json
python3 -B -m unittest np.tests.test_native_components np.benchmarks.atlas20.test_evidence
```

The unit tests audit the committed JSON under this directory. The shell
commands write new results in the working directory. Raw CNFs, logs and
multi-GB proofs are excluded from the archive.
