# Atlas 3.0 | Do certified short consequences help CaDiCaL?

**Keep the pocket pass offline.** None of the four distinct treatments
added a solve over the matched unchanged backend. The 14 baseball units
lost two seeds at the process deadline. Cellular automata solved on every
seed with or without the extra clauses. Hamiltonian cycle timed out across
all arms. Even before charging discovery, there is no evidence here to
justify a production preprocessor or reconstructing a continuous
preprocessing proof.

## Primary results

Four seeds per cell. All **48** fresh 60-second processes timed out.
The table reports verified solves among the other **48** processes at
300 seconds. A dash means that the identical treatment is already
represented in this row.

| Case | Raw | Base | Replay only | Units only | Units and binaries |
|---|---:|---:|---:|---:|---:|
| Baseball lineup | — | 3/4 | 3/4 | **1/4** | — |
| Cellular automata | 4/4 | 4/4 | 4/4 | 4/4 | 4/4 |
| Hamiltonian cycle | 0/4 | 0/4 | 0/4 | — | 0/4 |

The table includes **27** in-budget SAT results. All **28** returned
assignments passed checks on the trial CNF and the original input.
All **21 distinct models** in the archive were checked again against
the original CNFs after packing. The [paired records](records.json)
include one verified late answer. Charging preparation changes no score.
No timeouts are evidence of unsatisfiability.

### Baseball lineup

| Seed | Base s | Replay s | 14 units s |
|---|---:|---:|---:|
| 0 | 263.69 | 267.76 | 300.04 (late) |
| 1 | 245.96 | 243.36 | timeout |
| 2 | 221.03 | 272.54 | 275.72 |
| 3 | timeout | timeout | timeout |

With the units, seed 0 returned a valid witness. CaDiCaL's [internal
real-time counter](timers.json) reported 299.89 s. The harness observed
exit after 300.04 s, including startup, shutdown and process polling.
Using the internal clock would give the units arm **2/4**. Either
convention leaves it behind the two 3/4 controls.

Conflicts alone miss an important effect. On seed 2, both unchanged
inputs took 15,009 conflicts and 67,615 decisions. Their times differed
by 51.51 seconds. The units arm took 15,023 conflicts but 143,418
decisions. A single time or conflict count is a poor proxy for cost
on this input.

### Cellular automata

All 20 long trials completed. This makes the conflict totals directly
comparable. Columns below report exact counts, with the percentage
relative to the unchanged residual.

| Input | Seed 0 | Seed 1 | Seed 2 | Seed 3 | Sum | Change |
|---|---:|---:|---:|---:|---:|---:|
| Raw | 3,593,578 | 3,189,906 | 2,771,246 | 3,674,000 | 13,228,730 | +10.66% |
| Residual | 3,282,915 | 3,312,691 | 2,463,845 | 2,894,585 | 11,954,036 | — |
| Replay | 3,282,915 | 3,312,691 | 2,463,845 | 2,894,585 | 11,954,036 | 0% |
| One unit | 2,680,436 | 3,280,750 | 3,200,238 | 3,361,829 | 12,523,253 | +4.76% |
| Unit and 64 binaries | 3,729,168 | 2,549,154 | 3,379,564 | 3,730,231 | 13,388,117 | +12.00% |

The unit reduced conflicts on seeds 0 and 1. Adding the binaries on
top improved only seed 1 and cost **6.91%** more conflicts in total
than the unit alone. The raw comparison matters here. The residual
itself saved conflicts on three seeds, even with no pocket clauses.
Four-run wall times totaled 989.32 s on that residual, 1,017.12 s
with just the unit and 1,061.37 s with the binaries added.

### Hamiltonian cycle

None of the four arms finished within either deadline. Timed runs count
conflicts reached before interruption. A lower value might simply mean
a slower search. For example, at 60 seconds the unchanged residual and
the replay control differed by 43,779 median conflicts with identical
solver inputs. The 62 binaries did not produce an answer.

## Why the first minute was misleading

The [48 follow-up runs](controls.json) repeat the first wave's seed,
CPU and input pairings. They are separate diagnostics.

**Baseball.** All 12 default 60-second processes stopped with zero
conflicts and zero decisions. CaDiCaL attributed at least 99.78% of
the profiled solve time to `lucky`, its early assignment heuristic.
The longer trials spent 65.26 to 92.46 seconds in that phase.
With `--no-lucky`, the solver reached 668 to 792 conflicts within
the short budget. All 12 still timed out. Disabling the heuristic
enables earlier CDCL on this input. Its effect on eventual solves
is unknown.

**Cellular automata and Hamiltonian cycle.** Each of the 36 runs used
`-c 250000` with a 60-second safety limit. The solver returned
UNKNOWN at 250,000 to 250,005 conflicts. Base and replay gave exactly
the same decisions and propagations in every matched pair. The table
gives medians of the four within-seed percentage changes. CPU time is
for the solver child only.

| Change at the conflict limit | Decisions | Propagations | CPU time |
|---|---:|---:|---:|
| Cellular, unit vs base | -20.61% | -3.99% | +4.42% |
| Cellular, full vs unit | +19.94% | +5.47% | -4.43% |
| Hamiltonian, full vs base | -1.89% | +6.63% | +0.28% |

The cellular unit reduced early decisions in **all four seeds** while
costing more CPU on all four. It also took more total conflicts to
reach a model across seeds. On Hamiltonian cycle the sign of each
difference varied by seed. The 0.28% median timing change is smaller
than the differences observed with identical inputs.

The replay-only median expense over both budgets was 54.93 ms on
baseball, 255.26 ms on cellular automata and 62.66 ms on Hamiltonian
cycle. Only the certified short clauses were tested. These data say
little about replacing entire regions or learning clauses during
search. No unseen benchmark was consumed and no production setting
changed.

## What changed in each arm

The [earlier study](../atlas31/README.md) certified the consequences.
All three GBD instances are labeled SAT. We selected them after
inspecting their structure and the archived competition results.

| Case | Backend input for base and replay | Units arm | Full arm |
|---|---|---:|---:|
| Baseball lineup `792b33e1` | Raw | 14 units | Identical to units |
| Cellular automata `cd361d33` | Fixed residual | 1 unit | 1 unit and 64 binaries |
| Hamiltonian cycle `7f3b4902` | Fixed residual | Identical to replay | 62 binaries |

Base runs the unchanged backend. Replay additionally checks the full
saved RUP derivation immediately before launching the backend, without
altering its input. Units and full do that same replay and use files with
only the selected conclusions appended, in certificate order. None of
the intermediate proof clauses enter CDCL. The added clauses are
ordinary input clauses. No region is deleted.

We ran raw CaDiCaL as an additional control in both residual cases.
This separates the effect of running a new solver on a simplified
formula from the effect of supplying new clauses. The residual was
made once per case with `-q -n -P1 -c 0 -o residual.cnf -e stack`
using the default preprocessing seed. Every search seed used exactly
those bytes. Identical arms in the table share observations. Only
cellular automata has a meaningful units versus units-plus-binaries
comparison.

### Evidence and scoring

* The [manifest](manifest.json) records the inputs, plan, executable,
  runner, flags and promotion rule. The [runner](experiment.py)
  verifies the original GBD hashes and requires the precise RR176
  input bytes for every saved prefix. It compared all 1,789 cited
  premises by ID and signed literal multiset with the actual files
  and replayed all 52,077 RUP additions. The [collector](collect.py)
  repeated those checks and rehashed all solver inputs after the run.
* All arms used a single stock CaDiCaL 3.1.0 build from the repository
  pins, GCC 11.5.0 on Linux x86-64. Its digest differs from the previous
  census. It embeds absolute source paths. Both residual CNFs reproduced
  the archived digests exactly. No cross-build search comparison is
  implied.
* The two waves used independent processes, `--seed=0` through
  `--seed=3`, `--modelalllits`, `-w`, and `-t 60` or `-t 300`.
  Each wave used 48 separate physical cores on a dual EPYC 7542.
  Matched arms stayed on one socket, with randomized placement.
  Each case/seed switched sockets for the second wave. Address-space
  limits per solver were 3,800 MiB on baseball and 1,664 MiB elsewhere,
  totaling 103.03 GiB on a 251 GiB host. A child process could finish
  shutdown past its native alarm. The watchdog allowed 15 extra seconds
  to collect statistics. No scoring credit applies past the cutoff.
* [Primary records](records.json) measure backend elapsed time from
  launch through exit, including parsing and model output. Each offline
  check is timed separately. The stricter comparison also charges
  preprocessing, materialization, the premise audit and per-run replay
  where applicable. Even that figure excludes discovery and prefix
  synthesis. This measures the utility of already available conclusions.
* Credit requires a complete assignment satisfying the actual solver
  input and the original CNF. For residual answers the collector applies
  CaDiCaL's extension stack in file order before verifying the original.
  The SAT exit code alone earns no credit. Unexpected exits stop the
  experiment. An isolated end-to-end test exercises reconstruction on a
  small satisfiable input.
* An initial 60-second run exposed a logging mistake. With `-w`,
  CaDiCaL writes `c UNKNOWN` to the result file. The first runner
  expected it on standard output and stopped before the 300-second
  wave. We discarded those 48 timeouts and restarted both waves after
  fixing the reader. The schedule and gate were unchanged. The final
  manifest was written before the restart's first timed trial. This
  is a retired-input diagnostic, with the short outcome already known.

### Promotion rule

For each case and treatment, require at least two 300-second wins and
zero losses against **each** applicable control, no net regression at
60 seconds and retention of every long win with preparation charged.
[Scoring code](report.py) pairs by instance, cutoff and seed. The
[additional controls](controls.py) are exploratory and cannot qualify
a treatment for promotion.

## Reproduction

The following commands check the archived data and print the paired
summaries without retrieving any benchmarks.

```sh
python -B -m unittest np.benchmarks.atlas32.test_evidence
python -B -m np.benchmarks.atlas32.report
```

For the full experiment use an idle Linux workspace with the two-socket
layout and memory above. Run from a fresh repository copy with no
`paired/` directory. The harness selects just the three cases from
the archived panel and fetches missing files. Keep the generated
artifacts separate from this archive.

```sh
export CC=/usr/bin/gcc CXX=/usr/bin/g++ SOURCE_DATE_EPOCH=1797552000
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B -m np.native_sat.build --fetch --dependencies-only
nice -n 12 python3 -B -m np.benchmarks.atlas32.experiment
nice -n 14 python3 -B -m np.benchmarks.atlas32.collect
nice -n 12 python3 -B -m np.benchmarks.atlas32.controls
python3 -B -m np.benchmarks.atlas32.timers
python3 -B -m np.benchmarks.atlas32.models --pack
```

The timing records include hashes of the transient solver logs.
The archive includes per-run counters, hashes, rounded clocks and the
[distinct original assignments](models.xz). The decompressed stream
contains one byte per variable preceded by a zero byte for variable
zero, concatenated in increasing assignment digest order. The
[reader](models.py) checks dimensions, values and hashes. Use
`python -B -m np.benchmarks.atlas32.models --full` to check every
distinct model against the original clauses, retrieving absent inputs.
The exact proof prefixes and cited rows remain available
in the [RR176 certificate bundle](../atlas31/certificates).
