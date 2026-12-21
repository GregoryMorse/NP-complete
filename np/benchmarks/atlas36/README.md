# Atlas 3.2 development study

**The proof window recovered one more input on the retired 29-case
focus sample.** A separate exact-count experiment produced three more
original-CNF LRAT certificates with supplied partitions. Those three
are offline results. No fresh holdout or backend comparison was run.

## Completion after proof commitment

The [frontend](../../native_sat/atlas.hpp) arms the final text LRAT
destination once. After a successful obstruction check and before
certificate generation or replay, the engine prints and flushes
`c proof-ready`. Dry runs, scratch traces, SAT paths, DRAT, and
ordinary integrated CDCL calls do not arm this signal. This includes
the dense, sparse, binary, activation, omission, modular, Tutte and
ordered packing proofs. The marker commits to a proof plan. The
checker still decides whether the proof is valid.

The [controller](../../native_sat/route.py) reads at most 256 bytes
of complete marker lines at a deadline. An earlier binary, support or
transport marker can coexist with the new one. The longest eligible
absolute deadline wins and a shorter grant can later be extended at its
own expiry. There is no polling on ordinary early exits. All windows
start at solver launch, share the global limit and never add time to
one another. The default `--proof-ms 1000` allows one second total.
Use `--proof-ms 0` to disable just this extension. A slow write,
failed replay or timeout is still possible. The driver discards timed
out traces. Checker time is reported separately.

[Address transport](../../native_sat/dense_hall.cpp) now uses exact
packed signed binary keys and admits up to 64 demands. With p demands,
n sites, c=p-1 and b=ceil(log2 p), the preflight caps

    npb + 2ncb + pc(b+1) + cp(p-1)/2 + npc + np + p + H(c)

at 1.5 million additions, with H from RR145. This does not bound hint
bytes alone. Existing site and variable caps still apply. The clause
screen moved to 270,000 because a 64 by 64 by 63 input already takes
260,256 clauses. [The boundary test](../../tests/test_native_hall_transport.py)
checked its 1,399,259 additions and rejected the same input with one
required exclusion removed. RR180 and RR182 limits are unchanged.

## Paired timings

[Three arms](run.py) ran sequentially, with case order and arm order
shuffled each repetition using a single fixed generator. All three
use the same controller, 100 ms base budget, existing candidate windows,
8 s overall safety limit and no CDCL backend. We pinned a single Linux
CPU with low scheduling priority and a 3,500,000 KiB virtual memory limit.
Each run includes process startup and reap time, so recorded timeouts
can exceed the requested cutoff. One host, one input set and three
repeats measure runtime stability, not three independent samples.

| Frontend | Verified per repeat | Refutations | Unknown | Timeouts | Proof grants |
|---|---:|---:|---:|---:|---:|
| Frozen 3.1 | 15/29 | 45 | 27 | 15 | 0 |
| 3.2 window disabled | 15/29 | 45 | 24 | 18 | 0 |
| 3.2 default | 16/29 | 48 | 24 | 15 | 3 |

* **23c4e178**, 60 by 60 by 59. 3.1 returned UNKNOWN. With the larger
  shape limit but the new window off, all three trials timed out.
  With the window on, all three completed in 239.75 to 242.07 ms.
  Each produced the same 99,145,765-byte proof with 1,155,405 additions.
  Median checker time was 1.195 s.
* **eaf2f080**, 8 by 250 by 7. All nine default-budget runs finished
  in 86.58 to 89.22 ms. The slower [study 35](../atlas35/README.md)
  timings did not reproduce here. We count no gain for this input.
  A **post-hoc 75 ms** cutoff on the identical 3.2 executable gave
  0/3 with the window disabled and 3/3 with it enabled. All three
  matches were byte-identical to the ordinary 34,083-step certificate.
* Every one of the 138 timed answers passed `lrat-check`. The
  [strict checker](../atlas33/strict.py) replayed all 16 distinct
  traces, totaling 1,431,681 additions. No successful case regressed.
  There were zero unsuccessful grants out of three at 100 ms.
  This small sample does not establish a universal failure rate.

[Final trials](regression.json) and [sensitivity data](certificates.json)
use the frontend built at `8832723`. The [initial trials](initial/regression.json)
and [initial sensitivity](initial/certificates.json) used `1cc8f4d`
before correcting the 64-demand clause screen. All 261 paired statuses,
grant lists and proof digests agreed between builds. We report only
the final build above. The stock and CDCL scores from study 35 stand.

## Why changing the sequential-counter caps would miss all seven

The [audit](audit.py) checks the original generators' numbering and the
[locked input hashes](../atlas35/inputs1.json). It does not infer a layout
from an arbitrary permutation. The [witness file](audit.json) contains the
clique partitions or integer weights, plus summaries of the two circuits.

### Independent sets

All five inputs use a one-hot state for the **exact count** after each
vertex. Each Boolean input either preserves or increments that count.
Overflow is forbidden, states too low to finish are pinned false, and
the goal is exactly K. For a graph with N vertices, the first N variables
are the choices. Row i then allocates counts 0 through min(i,K). Its
live interval begins at max(0,K-N+i). We reconstructed every non-graph
clause as a multiset, including reverse transitions, duplicate clauses,
all live-row exclusions, and all endpoint units. The only other clauses
were binary exclusions between distinct original vertices.

| GBD | Vertices | K | Edges | Maximal cliques | Evidence |
|---|---:|---:|---:|---:|---|
| 4a8285a5 | 256 | 68 | 1,312 | 532 | partition into 67 |
| 6c52aca5 | 256 | 71 | 1,312 | 532 | partition into 67 |
| dd5fc8da | 256 | 70 | 1,664 | 664 | partition into 62 |
| a917b02a | 512 | 67 | 6,912 | 1,004 | at least 69 required |
| cccee4b0 | 512 | 96 | 4,032 | 1,802 | at least 107 required |

For an upper witness, solve a small set-cover problem over maximal
cliques, remove overlap, then recheck every vertex and every pair in
each group. We make no minimality claim. For a lower witness, assign
nonnegative integer weights to the vertices. If every maximal clique
weighs at most M, so does every clique. Hence any partition needs at
least ceil(total/M) groups. The exact ratios are 6,874,997/100,002 and
10,662,495/100,001. These bounds rule out this particular proof strategy
even on the UNSAT case a917b02a. They say nothing about stronger cuts.
The benchmark label for cccee4b0 is SAT. SciPy only proposes candidates.
Replay enumerates all maximal cliques and checks the integers with no
floating-point trust.

### Positive covers

| GBD | Demand clauses | Choices | Decoded upper bound | Auxiliary gates | Final exclusions |
|---|---:|---:|---:|---:|---:|
| 5a0120a4 | 308 of width 4 | 63 | 27 | 305 | 36 |
| f293dc11 | 315 of width 3 | 66 | 35 | 866 | 31 |

The first uses forward totalizer-style merges with multiple conjunctive
ways to reach a threshold. The second uses a sorting network of two-
and three-input threshold gates, including majority gates and 1,326
reverse clauses. We checked the following exact projection separately
from the positive demands.

* Each auxiliary output is assigned the OR of its forward antecedents.
  They form a directed acyclic graph. The clauses force at least these
  values under every extension of the primary assignment.
* Reduced ordered decision diagrams show that the canonical assignment
  satisfies every remaining gate clause. The OR of all forbidden output
  pairs is identical to an independently constructed popcount threshold
  at 28 or 36. If the threshold fires, monotonicity makes every extension
  fail. Otherwise this assignment witnesses the projection.
* There are no pair exclusions among primary choices. Even the isolated
  counter permits every pair. There is no direct nontrivial clique
  partition of the primary conflict graph. Equivalently, on the
  omission side these demands forbid triples or quadruples, with no
  direct pairwise cliques. Disjoint positive demands give at most 15 or
  22, and the fractional assignments 1/4 or 1/3 cost 63/4 or 22.

These are encoding and method-limit checks. Neither positive cover was
refuted by this study.

## Offline rank certificates

[The compiler](prefix.cpp) accepts a supplied state layout and clique
partition. It uses no graph solver during emission. Each required premise
is looked up by sorted literals in the original DIMACS. Only the first
h+1 ranks are needed for h cliques, even when K is larger.

1. For a vertex i in group g, its selection and post-state r write
   Y(r,g). The opposite RAT direction reads the rank back under selection
   of i. Resolvents for other potential writers cite the input graph
   edge. If the state is outside its live interval, that read excludes
   selection. A negative pivot on the later rank with the previous
   read and one row exclusion proves each cross-rank mutex.
2. Introduce one flag for each rank disjunction. If a rank r is absent,
   block every prefix count t at least r. A state can only be reached
   by staying at t or incrementing t-1. At t=r the increment would
   write the missing rank. At the diagonal i=t, derive selection from
   the previous row and the no-change transitions. The final unit
   discharges the flag, yielding the rank disjunction.
3. [RR145](../../native_sat/dense_hall.cpp) contracts the resulting
   (h+1) by h rectangle. [PrefixRanks.lean](../../formal/NPFormal/PrefixRanks.lean)
   proves rank attainment and the deficit from the backwards step,
   endpoint and exclusivity assumptions. The DIMACS reader, clique search
   and LRAT emitter remain outside that Lean theorem.

| GBD | Prefix additions | Hall additions | Emit incl. input | lrat-check | Strict replay |
|---|---:|---:|---:|---:|---:|
| 4a8285a5 | 631,108 | 1,093,775 | 0.505 s | 1.222 s | 12.36 s |
| 6c52aca5 | 661,813 | 1,093,775 | 0.523 s | 1.253 s | 12.65 s |
| dd5fc8da | 612,619 | 866,140 | 0.481 s | 1.067 s | 10.65 s |

Both checkers accepted all 4,959,230 additions against the **original**
CNFs. Emission includes input parsing, clause indexing, validation of
the supplied clique edges and text LRAT output. It excludes discovering
the counter layout, finding the partition and checking the output.
The [three digests and replay counts](certificates.json) agree with
the initial build. The runner regenerates proofs in temporary storage.
They are not committed. These figures do not predict end-to-end search
cost. A robust detector for shuffled layouts and a bounded partition
finder are still needed before considering default activation.

## Reproduction

The archived summaries and small controls run without the large inputs.
Put g++ on PATH for the C++ positive, missing-premise and corrupt-trace
tests. The native tests need a built frontend and the two checkers.

```sh
python -B -m unittest np.benchmarks.atlas36.test_evidence np.tests.test_native_completion
python -B -m unittest np.tests.test_native_hall_transport np.tests.test_native_binary_hall
(cd np/formal && lake build NPFormal.PrefixRanks)
```

For server reproduction use a disposable Linux checkout, GCC 11.5,
Python 3.12 and the [study 35 setup](../atlas35/README.md#reproduction).
The baseline was built from `ba1311a` with the study 35 flags and the
same path normalization. Save the archived 3.1 binary as `prior-front`
in the checkout root and build the 3.2 frontend and pinned checkers.
[The runner](run.py) enforces the prior binary digest and checks the
raw file hash for every case. To populate an empty cache with the
public inputs and run the experiments, use the following commands
after checking local resource availability.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
ulimit -v 3500000
python3 -B - <<'PY'
import json
from np.benchmarks.atlas08.panel import get
from np.benchmarks.atlas36.run import INPUTS
for case in json.loads(INPUTS.read_bytes())["instances"]:
    get({k:case[k] for k in ("gbd","filename")})
PY
nice -n 15 taskset -c 36 python3 -B -m np.benchmarks.atlas36.run prior-front
python3 -B -m np.benchmarks.atlas36.audit
g++ -std=c++17 -O2 -Wall -Wextra -Wpedantic -I np/native_sat \
    np/benchmarks/atlas36/prefix.cpp np/native_sat/dense_hall.cpp -o prefix
nice -n 15 taskset -c 36 python3 -B -m np.benchmarks.atlas36.certificates ./prefix np/benchmarks/atlas36/audit.json
```

The audit rechecks all seven saved witnesses directly. Optional
`python3 -B -m np.benchmarks.atlas36.audit --generate` proposes
new witnesses in a fresh root-level audit.json with SciPy 1.13.1 and
NumPy. A different valid partition can change the certificate bytes.
The timing runners likewise require fresh root-level output files.
