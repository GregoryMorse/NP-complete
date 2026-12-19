# Atlas 2.0 experiments with binary proofs and live search

The [follow-up](CHOICE.md) checks the first guarded clauses found on
a real coloring instance, tests selective observation and reports the
remaining three interval submissions separately.

These follow-ups use [retired public instances](../atlas13/RESULTS.md).
The [production frontend](README.md) remains unchanged in behaviour.
The two new paths are experiments. Neither changes the frozen scores.

## Smaller proofs, same inferences

We used the five pinned Linux binaries from [1.3](../atlas13/long_freeze.json),
seed zero, one CPU per worker, 12,000,000,000 bytes per no-swap scope,
300 seconds for solving and 600 for checking. All sizes below use decimal GB.
The [new records](binary.json) and [original controls](diagnostics.json)
include both cgroup peaks and child RSS. Runs were concurrent across
configurations on an otherwise lightly loaded server. This is a feasibility
test with one measurement per configuration. Timing differences mix
execution order, machine load and I/O.

Dropping `--no-binary` enabled each solver's binary default. An initial
attempt to name the option explicitly was rejected by the two Kissat
variants before reading their inputs. We reran those commands with the
flag omitted. We checked the binary record tags and reconstructed every
complete text proof. All five reconstructions matched the previous
SHA-256 digests, including the duplicate AE page-advice control.

| Input | Engine | Text GB | Binary GB | Binary solve s | Default / forward verification |
|---|---|---:|---:|---:|---|
| 08455b2e | AE | 4.113 | 1.906 | 53.54 | timeout / timeout |
| 08455b2e | Kissat | 4.050 | 1.884 | 64.29 | timeout / timeout |
| 08455b2e | CaDiCaL | 1.329 | 0.596 | 177.92 | LRAT verified in 22.96 s after 4.41 s conversion |
| 5a72cb58 | AE | 9.394 | 4.313 | 116.25 | OOM 399.44 s / OOM 397.73 s |
| 5a72cb58 | AE with advice | 9.394 | 4.313 | 118.02 | OOM 404.29 s / omitted |
| 5a72cb58 | CaDiCaL | incomplete | incomplete | OOM 149.44 | no complete proof |
| 5a72cb58 | CaDiCaL with advice | incomplete | incomplete | OOM 149.36 | no complete proof |

DRAT used `drat-trim -i` and `-i -f` directly on the binary files.
The [decoder](decode.cpp) was used only for the separate digest audit
of those files. For LRAT, the pinned checker accepts text. Conversion
to text is therefore included as a separate cost. The previous text
check took 22.66 s. The binary solver generated a smaller file, but
replay still needed the expanded copy here. The decoder deliberately
limits numbers to the 32-bit signed range of this checker.

### What the memory measurements establish

The [runner](probes.py) samples `memory.stat` every ten seconds.
For the advice variant it asks the filesystem to flush finished output
and calls `POSIX_FADV_DONTNEED` on whole 64 MiB blocks of the private
proof file. These operations overlap the solver. No host-wide cache
settings changed.

| Large input, solving | Highest sampled file charge GB | Cgroup peak GB | Peak child RSS GB |
|---|---:|---:|---:|
| AE | 3.825 | 12.000 | 9.740 |
| AE with advice | 0.195 | 9.916 | 9.741 |
| CaDiCaL | 0.385 | 12.000 | 11.960 |
| CaDiCaL with advice | 0.103 | 12.000 | 11.961 |

Each checker ran in its own new scope. Output file size cannot be
subtracted from that scope's cap to infer checker headroom. The last
sample of the earlier large ASCII forward check, at 480.5 s, recorded
11.959 GB anonymous and just 0.017 GB file charges. The process died
at 481.1 s. The binary forward run also reached 11.958 GB peak RSS.
Similarly, subtracting peak RSS from peak cgroup charge mixes distinct
quantities and potentially different times. At 260.3 s the earlier
20 GB CaDiCaL LRAT run charged 12.633 GB anonymous and 5.436 GB file
in a single sample. These data support using binary output to reduce
storage and testing advice under memory pressure. No additional DRAT
proof verified. The experiment covers three distinct failed DRAT traces,
two inputs and one checker implementation.

## Learning a checked clause inside CaDiCaL

The [live driver](../../native_sat/live/main.cpp) connects a proof
tracer and an IPASIR-UP propagator. It runs one uninterrupted solve.
It neither pauses and resumes at each milestone nor inserts an external
clause as an unchecked premise. Its baseline also uses the proof bridge,
so it is distinct from the stock command-line binary.

* **Root.** Keep a live map of external proof events, drop deleted
  premises, and snapshot irredundant clauses plus redundant units and
  binaries. Skip oversized clauses. This is a sound relaxation of the
  active formula. A failed search leaves the solver untouched.
* **Guarded.** Observe the input variables, retain the first signed
  decisions on the current trail, and probe up to four levels by default.
  CaDiCaL 3.1.0 uses a variable-index lookup in `is_decision`. The driver
  queries the absolute index and retains the original assignment sign.
  A signed fixture caught missing negative decisions in the preliminary
  implementation. We reran the panel with the corrected build.
* **Search and certification.** Try component Hall, clique Hall and
  graph parity, first on the restricted rows and then after at most six
  unit-propagation passes. Materialize shortened clauses using RUP hints.
  Discharge by appending the negated prefix to each new clause. Rename
  proof labels and allocate a disjoint range for fresh variables on every
  committed proof. The external clause becomes usable only with the
  corresponding proof transaction. A returned unit schedules another
  root check. [Proof details](../../native_sat/PROOFS.md) describe the
  conditions under which the transformation works.
* **Controls.** Plain disconnects the propagator. Observer-only runs the
  same observation policy and schedule with inference disabled. The
  guarded modes observe all input variables, potentially restricting
  preprocessing. The root-only modes request no observed variables.

### Constructed controls

We verified all 21 LRAT files directly against their original input.
In the [fixture archive](fixtures.json), active and observer share
deliberately preferred starting decisions. The plain solver has no
decision callback. The binaries for these small controls were built
on Windows. These conflict counts measure designed examples.

| Detector | Exposed structure | Plain | Observer | Active |
|---|---|---:|---:|---:|
| Component Hall | learned unit | 263 | 306 | 1 |
| Clique Hall | learned unit | 932 | 1,052 | 1 |
| Graph parity | learned unit | 12 | 10 | 1 |
| Clique Hall | learned binary | 908 | 967 | 1 |
| Component Hall | two guarded branches | 514 | 511 | 0 |
| Clique Hall | two guarded branches | 1,834 | 1,856 | 0 |
| Graph parity | two guarded branches | 17 | 20 | 0 |

For example, replace one exclusion C of a 7-by-6 pigeonhole formula
by (C ∨ z) and (C ∨ ¬z). Direct the first decisions to falsify C.
CDCL learns C on conflict one. Its new proof label completes the
rectangle, and clique Hall closes the proof in 716 structural additions.
The two-branch controls first learn a unit and then reuse it to close
the other branch. Zero CDCL conflicts still involves structural work.
[Tests](../../tests/test_native_live.py) include three-decision signed
prefixes, one-sided SAT controls, empty formulas, empty clauses, proof
replay and 60 small random formulas checked by exhaustive assignment.

### Retired 48-run feasibility probe

The [Linux archive](live.json) covers the eight non-safety UNSAT
misses remaining after interval matching. Each input ran six configurations,
each under a separate 2 GB cgroup on the same core for that input. The
order was fixed by a hash of the input key and mode. We stopped at
205,000 conflicts or 20 seconds. Milestones were 10k, 50k and 200k.
The normal scan allowance was 20 ms per prefix. The additional diagnostic
arm increased it to 100 ms. These are cooperative budgets, checked
between operations. A long individual scan can exceed the nominal time.

**Zero verified solves.** 41 processes returned UNKNOWN at their
conflict limit. Seven hit the outer wall deadline. The deadline killed
the process before final counters, so those rows are excluded from
the probe totals. No committed structural clause was recorded.

| Mode | Conflict-limited | Timed out | Recorded probes or observer callbacks at scheduled depths | Expired probes |
|---|---:|---:|---:|---:|
| Plain | 7 | 1 | 0 | 0 |
| Observer, root only | 7 | 1 | 21 | 0 |
| Active, root only | 7 | 1 | 21 | 15 |
| Observer, depth 4 | 7 | 1 | 105 | 0 |
| Active, depth 4 | 7 | 1 | 105 | 65 |
| Active, depth 4, 100 ms | 6 | 2 | 90 | 0 |

All six clique-width runs timed out. The longer scan arm also timed
out on Brent `f08b3567`. For each finished active run, the paired observer
with the same observation policy recorded identical decisions and
conflicts. Observation itself changed search. For example, on Brent
`d8fa4265`, the plain run used 7.12 s to reach its conflict budget,
the depth-four observer used 15.32 s and active depth four used 15.34 s.
Single timings are noisy. On the six cases with complete longer-cap
data, a larger budget removed expirations but supplied no new clauses.

The recovered structures thus support checked conditional learning in
controlled examples. The panel gives no reason to enable the driver by
default. A more discriminating next test would track which short learned
clauses actually complete a candidate slot or table and trigger a local
update there. The current driver rebuilds the snapshot at each probe.
It has no native bilinear equation recognizer.

## Reproduction

Use the [same private working layout](README.md#reproduction), pinned
solvers, checkers, public input digests and resource constraints as the
original diagnostics. Binary jobs require Linux, user systemd scopes,
cgroup v2 and CPU IDs 44–54 on the study server. The live panel used
32–39. Adapt affinity for other hosts. Use a fresh directory, as completed
probe records are reused. The two large inputs are the safety cases in
the first table. The other eight input keys are listed in [live.py](live.py).
The Windows fixtures require the same locally built live driver and
checker. Scripts read the archived text proofs' digests from
[diagnostics.json](diagnostics.json).

```sh
python3 -B -m np.benchmarks.atlas20.probes binary
g++ -std=c++17 -O3 np/benchmarks/atlas20/decode.cpp -o decode
python3 -B -m np.benchmarks.atlas20.binary
python3 -B -m np.benchmarks.atlas20.binary collect > binary.json
python3 -B -m np.native_sat.build --live-only
python3 -B -m np.benchmarks.atlas20.fixtures > fixtures.json
python3 -B -m np.benchmarks.atlas20.live > live.json
python3 -B -m unittest np.tests.test_native_live np.benchmarks.atlas20.test_live
```

The commands write new JSON files in the working directory. The offline
tests verify the archived copies. Public CNFs, proof files and build
products are excluded from the repository.
