# Atlas 3.3 automatic exact-count Hall

The [native frontend](../../native_sat/prefix_ranks.cpp) now refutes
three retired independent-set formulas directly from signed DIMACS.
On the 29 [study 35 focus inputs](../atlas35/inputs1.json), the
verified count rose from **16 to 19** in every repetition. These
are frontend decisions before CDCL on development data. On the
[subsequent four-formula holdout](../atlas38/README.md) both versions
made zero decisions.

## Timed comparison

The [runner](run.py) paired the frozen 3.2 and 3.3 frontends over
three repeats with shuffled case and arm order. On the five independent-set
cases it added a control with the proof deadline extension disabled.
The 189 [trial records](results.json) exclude the separate layout tests.

| Frontend | Cases per repeat | Verified UNSAT over three repeats | Unknown | Timeout | Completion grants | Unsuccessful grants |
|---|---:|---:|---:|---:|---:|---:|
| 3.2 | 29 | 48 | 24 | 15 | 3 | 0 |
| 3.3 | 29 | 57 | 15 | 15 | 12 | 0 |
| 3.3 without proof completion, independent-set only | 5 | 0 | 3 | 12 | 0 | 0 |

All 16 common decisions retained identical proof digests. The same
ten formulas remained unresolved in every paired run. The nine new
timed decisions all became timeouts with completion disabled. The
other two independent-set inputs stayed unresolved. The
[study 36 integer witnesses](../atlas36/audit.json) already rule out
the required partitions there. No run used a fallback solver.

| GBD prefix | Inputs | Required count k | Cliques h | Ready ms | Median solve ms | Median check s | LRAT additions |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4a8285a5 | 256 | 68 | 67 | 31.60 | 178.37 | 1.025 | 1,307,192 |
| dd5fc8da | 256 | 70 | 69 | 33.15 | 194.07 | 1.109 | 1,423,899 |
| 6c52aca5 | 256 | 71 | 67 | 33.46 | 181.06 | 1.030 | 1,307,696 |

Solve and lrat-check times are separate medians from the timed trials.
Ready time comes from a second process measuring the first flushed
`c proof-ready` line from launch, including parsing. The base screen
is 100 ms. The existing RR184 mechanism allows **1,000 ms total**
after commitment, subject to the overall 8 s limit. Process teardown
can make observed timeouts exceed the screen.

## Layout controls

Each of the five sources was run unchanged and under three signed
variable permutations with shuffled clause order and literal order
([encoder](../../tests/test_native_frontend.py), seeds 187, 188, 189).
Each of the 20 inputs had one controller trial and one separately
timed direct run. These are robustness tests of the same graphs.

* All nine shuffled copies of the three refutations signaled in
  51.85–56.37 ms and finished in 201.38–218.52 ms under the controller.
  Their rank, clique count and LRAT addition counts stayed identical.
  Full recovery took 21.92–24.75 ms and partition search took 1.04–1.38 ms.
* No version of either remaining graph requested a grant. The controller
  timed out on a917b02a and returned unknown on cccee4b0. All eight
  direct runs produced empty proof files.
* Across the paired and layout runs, lrat-check accepted every emitted
  proof. The independent [strict checker](../atlas33/strict.py) replayed
  all 28 distinct traces, **17,586,829 additions**. The repeated copies
  have separate checks, with strict replay deduplicated by digest.

## RR187. One flag per rank

RR185 used separate propagation for different rank demands. Let
`p = h + 1 <= k`. Each selected vertex at live count r writes a tag
`Y[r,g]` for its clique g whenever r is at most p. Reading a different
rank in the same clique contradicts either a vertex exclusion or the
same layer's state mutex. [PrefixRanks](../../formal/NPFormal/PrefixRanks.lean)
gives the semantic rank argument.

Define F[0] as true and F[r] as F[r-1] AND the disjunction of Y[r,g]
over g. The LRAT extension writes the forward implications first.
Every reverse definition has only tautological pivot resolvents.
The key invariant is

```
S[i,t] implies F[min(t,p)]
```

With a stay, use the same predecessor rank. With an increment, combine
the lower flag with the tag just written. Above p the flag already holds.
For a diagonal state there is no same-rank predecessor. The proof uses
the earlier row's disjunction and no-change transitions to force
selection, with a binary premise at the first input. The goal unit
forces F[p]. Descending through the flags gives all p row demands for
one call to the [dense Hall proof](../../native_sat/dense_hall.cpp).

Each positive count occurs in n-k+1 live layers. For this emitter the
preflight adds the following counts.

| Part | Additions |
|---|---:|
| Rank writes and reads | p(n-k+1) + pn |
| Same-clique exclusions | h²p/2 |
| Flag definitions | hp + p + h |
| State propagation | 2k(n-k+1) |
| Extract units and demands | 2p |
| Hall tail | (11h³-6h²-2h)/3 |

[SharedRanks.lean](../../formal/NPFormal/SharedRanks.lean) proves flag
propagation and the final Hall implication, and evaluates the three
schedule counts in the kernel. Recognition and LRAT serialization remain
native code. The run checks the exact predicted count before returning
and the external checkers validate the actual derivations.

The three originals total 4,038,787 additions, 18.56% below the
[offline RR185 run](../atlas36/certificates.json) at 4,959,230.
This comparison includes different partition choices. For dd5fc8da
the new greedy search uses 69 cliques where the old supplied partition
used 62. The search stops at a sufficient witness and makes no
optimality claim.

## RR188. Recovery and limits

The endpoint unit alone does not identify a signed, shuffled machine.
Discovery uses the complete bidirectional encoding's balanced control
occurrences, polarity imbalance of state literals and shared state
incidences to order controls from input two. The common child of counts
zero and one orients each step. The capped layers disambiguate the
initial orientations. The remaining binary predecessor identifies input
one. The verifier separately locates the signed goal, reverse transitions,
diagonal premises, necessary live mutexes and actual graph clauses.

The [partition search](../../native_sat/rank_cover.hpp) enumerates
maximal cliques by pivoted Bron–Kerbosch, then peels a minimum-degree
uncovered vertex with a largest available clique. Four deterministic
tie orders precede a bounded branching search that discards dominated
subsets. It trims overlaps and checks coverage, disjointness and every
edge against original clauses before committing. All three original
wins used peeling. An [eight-vertex test](../../tests/test_native_prefix.py)
needs branching and checks the resulting trace under both layouts.

This is a recognizer for a specific exact-count encoding. Renaming,
reordering and polarity changes are supported. Missing transitions,
additional unrelated clauses or a different counter representation can
defeat discovery. Relevant guards include 20–50,000 declared variables,
2–7 ternaries per declared variable in aggregate, at most 1.5M clauses,
6–512 inputs, 3 ≤ k ≤ 96, 2k ≤ n, h ≤ 75 and at most two million
additions. Search has 4,096 maximal cliques, 2,000 branch nodes and
four million work units as limits. A failed search is inconclusive.
The pass requires Hall, tables and discovery enabled and has no runtime
dependency on a graph optimizer.

## Reproduction

The native code is frozen at `6032ac1`, with the [runner](run.py)
and Lean proof at `b6e200c`. Use a fresh Linux checkout, GCC 11.5,
Python 3.12.7 and the [study 36 build and cache setup](../atlas36/README.md#reproduction).
Build `86c4760` as `prior-front` and `6032ac1` as `atlas-front` using
the [compiler path mapping](../atlas26/build.sh). The archived records
include both executable hashes, controller hash, input manifest and
checker digest. Populate the cache from the 29 public locked sources
as in study 36. Run on a free core with adequate memory and disk.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
(ulimit -v 3500000 && nice -n 15 taskset -c 36 python3 -B -m np.benchmarks.atlas37.run prior-front)
python3 -B -m unittest np.benchmarks.atlas37.test_evidence np.tests.test_native_prefix
(cd np/formal && lake build NPFormal.SharedRanks)
```

The timing runner writes paired.json and then results.json to the
working directory. Only the complete latter record is archived.
Replaying saved data needs no remote connection. Native tests require
the compiled frontend and checkers.
