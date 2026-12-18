# Atlas 1.0 on held-out Main 2026 instances

**Atlas with AE-Kissat-MAB verified 27/80** and had the lowest PAR-2 sum
in this six-way run. The same AE backend alone verified 20. Atlas with
plain CaDiCaL verified 24 versus 17 for CaDiCaL alone and used much
less checker time than the AE configurations.

[Per-instance results and paired outcomes](RESULTS.md) ·
[Frozen implementation](https://github.com/GregoryMorse/NP-complete/tree/98387e8ccb3a0cea6a671233295eedc1705993ee/np/native_sat) ·
[Manifest](freeze.json)

| Configuration | Verified | PAR-2 sum (s) | Check time (s) |
|---|---:|---:|---:|
| CaDiCaL 3.1.0 | 17 | 7,810.15 | 40.28 |
| Kissat 4.0.4 | 17 | 7,799.78 | 508.64 |
| AE-Kissat-MAB | 20 | 7,620.83 | 549.83 |
| Atlas + CaDiCaL | 24 | 7,029.14 | 45.97 |
| Atlas + CaDiCaL factor | 21 | 7,399.66 | 42.35 |
| Atlas + AE | 27 | 6,890.62 | 577.99 |

## Which wins came from structure?

* **Five direct answers beat all three references.** Hall matching
  refuted FPGA routing and Sudoku PHP. The field pass solved two GF(3)
  systems. Factored parity solved Lights Out. Each of the three Atlas
  variants solved all five in 9–31 ms each, rounded to milliseconds.
* **One certified block sort helped CaDiCaL.** The clique case took
  128–129 ms with the plain and AE configurations, versus 7.89 s for
  Kissat, 17.88 s for AE and a CaDiCaL timeout. The earlier block
  detector proposed this plan. No IR proposal reached compilation here.
* **Two AE wins and one CaDiCaL win used untouched fallbacks.** Atlas
  with AE finished cardinality constraints in 55.96 s and Hamiltonian
  in 59.66 s. With CaDiCaL the cardinality input finished in 56.97 s.
  Stock runs of the corresponding backends timed out. A single trial
  near the cutoff cannot establish a search improvement on those inputs.
* **Factoring remains opt-in.** It lost three cases against Atlas with
  plain CaDiCaL and added none. Three DRAT checker timeouts on one
  software-verification instance received zero solve credit. No job
  reported an out-of-memory kill.

The two automatic configurations with plain CaDiCaL and AE each
recorded seven wins and zero losses against their respective backends.
All six arms together verified 31 distinct cases, leaving 49 unsolved.
These are single-seed measurements with a 60-second solver budget.

## What can be attributed to 1.0?

The [post-hoc control](replay09.py) rebuilt 0.9 at `31d436e` and replayed
the six verified structural cases using the same inputs and plain CaDiCaL
fallback, with three seconds for solving and 30 seconds for checking.
**All six also verified on 0.9**, using the same mechanism in each case.
The three LRAT proofs were byte-identical across versions. Model files
include run-specific diagnostics, so their digests need not agree.
[Control shard 0](previous0.json) and [control shard 1](previous1.json)
are separate from the 480 scored trials. This is a selected positive
control, with no inference about the other 74 instances.

The new cover proof succeeded in development. Neither new IR discovery
nor mixed search produced a distinct solve on the fresh panel. Both
XOR-shifting cases and the new graph-coloring case timed out for Atlas.
The evidence supports structural preprocessing on these inputs. It does
not establish an incremental held-out solve gain over 0.9 or a competition
ranking.

## What changed

* The [choice index](../../native_sat/choices.hpp) retains all the signed rows
  containing a given literal. The [cover pass](../../native_sat/flow.cpp)
  can use overlapping rows. The [field pass](../../native_sat/field.cpp)
  recognizes disjoint 2-, 3-, 5-, 7- and 11-valued variables, including
  shuffled digits. It can certify contradictions by bounded elimination
  of forbidden tuples. [Proof obligations and limits](../../native_sat/PROOFS.md#atlas-10-finite-domains)
  give the exact scope.
* [Paired individualization and refinement](../../native_sat/rewrite/individualize.hpp)
  proposes signed exchanges when the earlier block and slice heuristics fail.
  The original exact check and LRAT compiler still control acceptance. The
  screen admits some larger binary-heavy inputs. See [recognition limits](../../native_sat/rewrite/README.md#atlas-10-symmetry-proposals).
* [Mixed Boolean search](../../native_sat/mixed.cpp) maintains an incremental
  parity basis while branching on residual choices. Only a model satisfying
  the original clauses can exit through this path.
* Plain CaDiCaL remains the default. The new `--backend cadical-factor` enables
  factoring on untouched inputs. Every completed automatic rewrite uses plain
  CaDiCaL with LRAT, including when AE or factored CaDiCaL is the fallback.

## Development controls

The [eight retired inputs](retired.json) came from the earlier 44-case panel.
These used a two-second solver limit, 30 seconds for checking and a 1.8 GB
job cap. None of their outcomes contributes to the held-out scores.

| Retired family | Outcome | Solve (ms) | Check (ms) |
|---|---|---:|---:|
| Equivalence-chain principle | Cover LRAT | 47 | 43 |
| Linear equations | GF(3) model | 21 | 19 |
| Clique formulas | Block sort and LRAT | 284 | 164 |
| OR random XOR | OR projection LRAT | 24 | 20 |
| Lights out | Factored model | 8 | 11 |
| Sudoku PHP | Hall LRAT | 24 | 28 |
| Graph coloring | Timeout | 2,000 | — |
| XOR shifting | Timeout | 2,000 | — |

The [cascade generator and replay](cover.py) recover the complete multiset
of 111,923 original clauses in the equivalence-chain case. The [trace
audit](cover.json) finds 8,837 additions, 344 fresh variables and 935,035
bytes. Keeping all RAT definitions and removing unused RUP steps offline
gives 7,864 additions, maximum width 9 and 760,340 bytes. Both traces
passed `lrat-check`. The timing above is for the original unsliced proof.
The [Lean module](../../formal/NPFormal/ChoiceCover.lean) covers the
semantic argument and addition and variable recurrences.

The [small controls](../../tests/test_native_domains.py) include productive
IR and mixed-search examples. The implication triangles have eight source
models and four distinct projected models after sorting. All 32 combinations
of two parity constants and three pins on the five-variable Boolean puzzle
were compared with exhaustive assignment counts. These controls demonstrate
functionality independently of the incidence of those structures in the panel.

## Protocol

[Selection](selection.json) used the pinned [Main 2026 metadata](https://benchmark-database.de/?context=cnf&track=main_2026)
with known labels. We excluded all Main 2025 GBD and isomorphism hashes,
the 44 Main 2026 inputs from the earlier evaluation, and the listed excluded
families. The [selector](panel.py) uses a deterministic hash order, a balanced
quota and at most two cases per family. There are 46 singletons and 17 pairs.
Of the 80 new inputs, 31 share a family label with the earlier 44. This
tests new instances. Repeated labels and known-status sampling limit broader
conclusions about the distribution of competition problems.

Both builds matched [one frozen manifest](freeze.json) before either host
fetched the new CNFs. It includes the source files, adapter and binary hashes,
the selected IDs, seeds and limits. [Shard 0](inputs0.json) and [shard 1](inputs1.json)
pin both compressed and expanded bytes. The workers rehash expanded inputs.
All six arms for each instance ran on the same host, with one seed and a
deterministically shuffled arm order per case. The [runner](run.py) reuses the
0.8 cgroup and checking harness. A private worker substitutes AE-Kissat-MAB for
the Kissat executable in the `ae` and `atlas-ae` arms. The raw `engine` key
identifies this substitution even when the internal backend says `kissat`.

The two Linux hosts each had 251 GiB total memory and at least 232 GiB available
before launch. Each used at most ten low-priority workers on distinct physical
cores, each capped at 12,000,000,000 bytes including checker and no swap.
The controller checks host load, available memory and disk before scheduling.
One complete run per arm was allowed. A verified model or independently
replayed proof is required for credit. All solver and adapter time counts
towards the 60 s solver deadline. A separate 300 s deadline covers proof
replay. A checker timeout, memory failure or unsuccessful solve costs 120 s.
The logs retain hashes of successful certificates. Reproduction regenerates
the large certificates from the public inputs.

## Reproduction

Use the repository root and the frozen solver revision. To build and test
the controller locally, run

```sh
python -m np.native_sat.build --frontend-only
python -m np.native_sat.build --fetch --dependencies-only
python -m np.native_sat.rewrite.build
python -m np.benchmarks.blind25.build --fetch
python -m np.native_sat.rewrite.run input.cnf --mode auto --backend cadical-factor --proof out.proof
python -m unittest np.tests.test_native_domains np.benchmarks.atlas10.test_evidence
python -m np.benchmarks.atlas10.report
```

For the retired cases use `python -m np.benchmarks.atlas10.retired` in
a clean work directory at the repository root. To audit the original
chain separately give the retired CNF and proof to
`python -m np.benchmarks.atlas10.cover INPUT.cnf PROOF.lrat`.
Build the formal module in `np/formal` with `lake build NPFormal.ChoiceCover`.

The full runner requires Linux with a delegated systemd user cgroup v2
session. The original build used GCC 11.5.0, Python 3.12.7 and
`SOURCE_DATE_EPOCH=1797552000`. The pinned dependency builds normalized
the build root to the 0.8 reference path using `-ffile-prefix-map` for
matching executable digests. If local binaries differ, create a **separate
checkout** and move aside its copy of `freeze.json`. Run
`python3 -m np.benchmarks.atlas10.run freeze` there and keep this new
manifest with the reproduction. For shard i (0 or 1) run

```sh
python3 -m np.benchmarks.atlas10.panel lock "$i"
python3 -m np.benchmarks.atlas10.run "$i"
```

The runner writes `np/tmp/blind25/results10-$i.json`. For a reproduction
report, copy both new JSON files into the separate checkout's
`np/benchmarks/atlas10` directory and rerun the report generator.
The archive tests check the original digest and timing evidence.
