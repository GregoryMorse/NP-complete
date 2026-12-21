# Atlas 3.1 | One Hall proof for two choice stages

The 3.1 frontend proved **13 of 18** selected retired inputs UNSAT, up
from **5 of 18** for frozen 3.0. All eight gains repeated three times.
Seven were the five relativized pigeonhole misses, the remaining
Tseitin-labelled formula and the second chessboard from
[study 33](../atlas33/README.md). The eighth, `cb950b9a`, previously
needed a separate symmetry experiment. None of the four GI misses
closed. Their combined frontend time fell from 23.41 to 9.45 seconds
over 12 attempts.

These are development regressions. We inspected the inputs and tuned
the algorithms on them. This comparison measures the frontend alone.
It gives no estimate of incremental solves on unseen inputs or after
a CDCL fallback.

## Paired timings

Each hit is an UNSAT result verified by `lrat-check`. Times are medians
over three repetitions per version, including process launch. Checker
time is separate. A short miss can mean immediate handoff to the backend.
A dash indicates no proof in the timed 3.1 arm.

| GBD | 3.0 hits | 3.1 hits | 3.0 ms | 3.1 ms | 3.1 check ms | 3.1 path | Additions |
|---|---:|---:|---:|---:|---:|---|---:|
| 87040949 | 3 | 3 | 24.34 | 22.06 | 27.41 | hall | 32,128 |
| 87ec32f7 | 0 | 3 | 3.80 | 67.80 | 77.68 | implied-component | 90,926 |
| cb950b9a | 0 | 3 | 7.68 | 4.47 | 11.63 | activation-hall | 3,525 |
| 0041051c | 0 | 3 | 8.06 | 4.34 | 10.35 | activation-hall | 2,477 |
| 189e5991 | 3 | 3 | 54.33 | 11.99 | 40.60 | activation-hall | 44,125 |
| faea4b57 | 0 | 3 | 13.27 | 7.05 | 16.40 | activation-hall | 3,377 |
| 54ab5a53 | 0 | 3 | 23.10 | 30.61 | 131.01 | activation-hall | 145,790 |
| 0fa86232 | 0 | 3 | 20.69 | 45.76 | 126.93 | omission-hall | 151,007 |
| 2dd4b14a | 0 | 3 | 49.60 | 39.40 | 123.53 | activation-hall | 22,383 |
| 11564298 | 0 | 3 | 46.01 | 45.20 | 138.62 | activation-hall | 23,683 |
| b400f236 | 3 | 3 | 132.36 | 133.15 | 139.86 | binary-hall | 2,455 |
| 4dfe7816 | 0 | 0 | 1018.53 | 892.00 | - | - | - |
| 6ff70a3a | 3 | 3 | 2534.53 | 2540.46 | 2295.35 | support | 34,554 |
| 2748e075 | 0 | 0 | 1590.90 | 109.45 | - | - | - |
| 519ec7e2 | 0 | 0 | 2257.50 | 2033.64 | - | - | - |
| 0a11a3dc | 3 | 3 | 2854.09 | 2846.79 | 2540.45 | support | 38,938 |
| 161a7382 | 0 | 0 | 2935.72 | 109.33 | - | - | - |
| 0ed8c064 | 0 | 0 | 108.73 | 108.80 | - | - | - |

## RR179. Carry a demand address through the active sites

[Activation](../../native_sat/dense_hall.cpp) recovers p demands, n sites
and c = p - 1 colours. Each demand chooses at least one site. Choices
P(i,j) activate R(j), and distinct demands cannot use the same site.
Each active site must choose some Q(j,h). A guarded four-literal clause
forbids two different active sites choosing the same h. The recognizer
uses one site's clauses to propose the alignment of the palettes and
checks every pair for each colour. Multiple choices per row are allowed.

In particular, the width **8** includes the guard, leaving seven
colours. The five new triples (p,n,c) are (4,65,3), (4,90,3),
(8,160,7), (8,170,7) and (30,30,29). On rectangular instances an
unused site need never be active. A proof that forces every site active
as in the square RR174 construction would fail here.

1. Give each demand its distinct b = ceil(log2 p) bit address. For
   every P(i,j), force the site tag at j to equal i. Write positive
   pivot clauses first. Each opposite-bit RAT partner resolves to a
   demand exclusion at that site.
2. Copy the site tag into the colour tag when R(j) and Q(j,h) hold.
   Opposite-bit partners for the same site have tautological resolvents.
   Each other partner uses one guarded exclusion. These two steps impose
   no code requirement on an unused destination.
3. Define Y(i,h) to mean that h has address i. One differing bit gives
   a two-hint exclusion for every pair of demands at h. For each j
   derive P(i,j) AND Q(j,h) implies Y(i,h). Resolve over the palette,
   then over sites, to derive the Y row. Run **one** RR145 contraction
   of p rows into c slots.

With dense Hall addition count H and fresh count F the exact schedule is

```text
H(c) = (11c^3 - 6c^2 - 2c)/3       F(c) = 2(c^3 - c)/3
adds = npb + 2ncb + pc(b+1) + c binom(p,2) + npc + np + p + H(c)
fresh = nb + cb + pc + F(c)
```

This is O(np² + p³) **additions**. The second transport alone lists
n²cb RAT partners and n(n-1)cb exclusion hints. File size and checker
time can grow quadratically in n for fixed p. On `189e5991` the old
516,745 additions fell to 44,125 (91.5% fewer), with median checking
time down from 308.10 to 40.60 ms. Current screens include
4 <= p <= 48, p <= n <= 256, at most 30,000 variables and 40 to
250,000 clauses. Passing these screens does not imply recognition.

## RR180. Count omitted inputs in a forward sequential counter

The obstruction recovered from `0fa86232` is a vertex cover bound.
The CNF has 575 binary cover demands over 129 inputs, 128 x 103
auxiliary counter positions and 102 padding units. The [counter
reader](../../native_sat/threshold.cpp) guesses L from the unit count
and checks the actual carry, increment and overflow clauses. Its
bounded clique search starts from a minimum-degree vertex and finds
25 disjoint cliques covering the inputs. Each clique permits at most
one false input, so at least 104 inputs must be true. The counter
allows at most 103. No XOR extraction is necessary.

A one-way counter can have spuriously true flags. For a prefix of
length i, normalize threshold j to the conjunction M(i,j) of all raw
thresholds 1 through j. This retains forward carries and increments
and makes the row nested. Use true for threshold 0 and false for
overflow. For each r from 0 to n-L-1, the diagonal from M(r,0) to
M(r+L+1,L+1) must drop somewhere. The event

```text
E(r,j) = M(r+j,j) AND NOT M(r+j+1,j+1),    0 <= j <= L
```

forces zero-based input r+j false by the increment clause. Two ranks
cannot drop at the same position by nesting and carry. Two distinct
positions in the same clique cannot both be false by the cover demand.
Grouping these events by clique therefore gives a 26 by 25 Hall proof.
The recognizer currently tries padded counters with at most 160 inputs
and 2 to 30 cliques. Both this and RR179 are sufficient tests.

[HallTransport.lean](../../formal/NPFormal/HallTransport.lean) checks
the abstract address transport, binary distinguishability, Hall
contradiction, diagonal argument and normalization. It includes the
size functions and six numeric addition-count examples. C++ extraction,
LRAT generation and agreement with the formulas are tested separately.

## RR181. Recover binary demands in a sparse board

`87ec32f7` declares 58,317 variables and uses 1,157. The old 32,000
variable gate skipped it. Of 1,927 clauses, 236 are ternary or longer.
[Discovery](../../native_sat/discovery.cpp) finds six additional binary
choices on unused variables by unique signed occurrence. It removes
them from the implication index before projecting 459 exclusions by
paths of up to four edges. This route allows up to 100,000 declared
variables on inputs with at most 30,000 clauses.

[Component recovery](../../native_sat/components.hpp) filters out edges
without a common neighbour so stray conflicts cannot glue columns
together. It requires the retained components to be complete before
using them as slots. Removing exclusions is a relaxation. The witness
uses 241 of 242 demands against 240 slots. For this route the
[sparse pivot planner](../../native_sat/hall.cpp) also charges newly
created cells by column degree. The proof uses 8,014 pivot cells
and 90,926 additions including closure.

## GI time budgets

The [support probe](../../native_sat/support_lift.hpp) explains why
a single cutoff on the population after unary pruning would discard
both successful disjoint lifts.

| Input | After unary | After probes | Probes | Projected equations |
|---|---:|---:|---:|---:|
| 0a11a3dc | 28,704 | 11,528 | 6 | 11 |
| 6ff70a3a | 35,400 | 10,480 | 10 | 10 |
| 4dfe7816 | 16,960 | 16,960 | 32 | 0 |
| 519ec7e2 | 26,584 | 17,944 | 32 | 0 |

In automatic mode the last two now stop before probe 33 when more
than 12,288 classes and more than half the post-unary population
remain. Reading and filtering the graph still takes most of the
0.89 and 2.03 seconds. Both still receive the six-second window.

The other two misses have overlapping rows. The [deadline
screen](../../native_sat/completion.hpp) checks the first 2,048
clauses. If every variable occurs exactly twice in equally wide
choice rows of width d, withhold the support extension for N > 12,288
or d² > 2N, where N is the declared variable count. This avoids
expensive searches on `161a7382` and `2748e075` while allowing the
standalone prover to run on request. The rule is a heuristic and
can forgo useful work. Unproductive grants fell from 12 to 6 on
these four misses, with all six remaining grants unproductive.

Both versions miss the shuffled `0ed8c064` in the timed run. Its
initial sample does not trigger a grant. A separate 15-second
diagnostic verifies all 14 cases outside the four GI misses,
including the 86,981-addition proof for that input.

## Protocol and reproduction

[Input locks](targets.json) and [measurements](measurements.json)
record the 18 DIMACS hashes, binary digests, trial order, proof sizes,
digests, probe statistics and checks. The old executable and checker
match the [3.0 freeze](../atlas33/freeze.json). Linux, GCC 11.5,
Python 3.12, one pinned idle core, nice 15, 3,900,000 KiB virtual
address limit per process. No simultaneous measured jobs. For each
input the order was old/new, new/old, old/new at seed 0. Both use
the same controller with a 100 ms base budget and total deadlines
of 600 ms for binary choice, 3 s for planning and 6 s for support.
Process teardown can exceed these deadlines. The backend was disabled.

The 108 timed trials yielded 15 verified proofs, 36 UNKNOWNs and
3 timeouts on 3.0, then 39 proofs, 6 UNKNOWNs and 9 timeouts on 3.1.
Every timed proof and 14 separate diagnostic proofs passed native
checking with an independent 90 s limit apiece. All 39 timed 3.1
proofs matched their direct replay digests. A further byte-identical
regeneration of each of the seven study 33 gains passed the
[independent strict checker](../atlas33/strict.py) over 439,643
additions (165,569 RUP, 177,572 non-vacuous RAT and 96,502 pure).

Audit the archived results and print the table offline from the repo root.

```sh
python -B -m unittest np.benchmarks.atlas34.test_evidence
python -B -m np.benchmarks.atlas34.test_evidence
```

To repeat the full study use a fresh Linux scratch directory with
this revision at its root and a second export of `351a0af` in `old/`.
Use the frozen toolchain from study 33. The driver refuses a different
3.0 binary or checker. Select a free CPU on the host and allow about
2 GB disk. The download step verifies decompressed inputs from
[GBD](https://benchmark-database.de/). Keep regenerated results outside
the tracked study directory.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python3 -B -c 'from np.native_sat.build import sources,PINS; sources(PINS[1],True)'
bash np/benchmarks/atlas34/build.sh
python3 -B -m np.benchmarks.atlas34.fetch
(ulimit -v 3900000 && nice -n 15 taskset -c 36 python3 -B -m np.benchmarks.atlas34.experiment > results34.json)
```

The [native tests](../../tests/test_native_hall_transport.py) cover
signed permutations, interleaved cliques, missing premises, feasible
bounds, sparse numbering, stray conflicts, LRAT and DRAT. Run
`python -B -m unittest np.tests.test_native_hall_transport` after
building the native frontend and proof checkers.
