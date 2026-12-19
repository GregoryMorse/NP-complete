# Atlas 1.3 development results

The [300-second evaluation](RESULTS.md) is complete. Atlas 1.3 with
CaDiCaL scored 59/115, up one over the frozen 1.2.1 control on a
backend-only cutoff crossing. See [findings and research priorities](FINDINGS.md)
and the [offline comparison](compare.html). The development cases below
are separate from all 805 scored trials.

Both cyclic anti-bandwidth formulas that timed out on every arm of the
[1.2 pilot](../atlas12/RESULTS.md) now have independently checked
refutations. These are development results on retired inputs. The 1.2
table stays frozen.

The [overlapping symmetry audit](PAIRS.md) covers eight further retired
inputs. It explains why signed pair sorting cannot remove models on
these files and checks a positive control above two million clauses.

| Retired input | Result | Solve | Check | Peak solver RSS | LRAT additions | Proof bytes |
|---|---|---:|---:|---:|---:|---:|
| `c300445f` · distance 36 | Guarded Hall | 886 ms | 3.05 s | 223.4 MiB | 286,348 | 56,747,509 |
| `dbbcaa77` · distance 39 | Direct Hall | 510 ms | 2.29 s | 154.5 MiB | 4,631 | 253,278 |
| `166e1e5a` · cardinality | Unknown | 14 ms | — | 18.8 MiB | — | — |
| `37c88155` · scheduling | Unknown | 6 ms | — | 3.0 MiB | — | — |

[Replay records](retired.json) include exact timings, peak RSS in KiB,
original clause-width histograms and binary and proof hashes. The times
include process launch. One seed, one run per case, no CDCL backend.
The standalone replay has a 15 s timeout, independent checking has 60 s,
and both successful runs fit the new 2 s automatic frontend allowance.
Two builds reproduced the same two proof hashes.

## What was hiding in the two large formulas

Both contain 420 clauses of width 420 and another 420 clauses of
width 12 or 11. The latter encode compressed choices. A bounded search
found 12 mutually conflicting rows. At distance 39 the 11 columns
already have all the required exclusions. The earlier frontend skipped
the 7.95-million-clause input before matching.

At distance 36 the compressed rectangle is square. The same 12 rows
would require 432 positions around a circle of 420. The proof splits
the circle into 35 bins of 12 positions. Fix any occupied bin for the
first row. For each of the 11 remaining rows five bins are excluded,
including the anchor. The remaining 30 bins fit ten windows of three
bins. Each window can serve at most one row. The compiler derives the
exclusions from original binary implications, reuses the windows across
all 35 anchors and closes the anchor disjunction. No graph name, input
hash, rotation symmetry or unique-choice assumption is needed.

[Proof design](../../native_sat/PROOFS.md#atlas-13-guarded-windows-and-division)
and the [Lean module](../../formal/NPFormal/WindowHall.lean) describe
the scope. The detector depends on a useful order of the input clauses
and alternatives. It can miss a shuffled copy. The compiled proof still
has to verify against the exact original input.

## Two limits on counting

The 851-variable cardinality instance has 308 positive four-literal
demands over 63 choices. Setting every choice to 1/4 is feasible for
the cover relaxation. The [rational dual](cover_weights.json) uses 63
nonzero weights on the zero-based demands in file order. Each choice
has total weight exactly one. The two objectives coincide at **63/4**.
A single nonnegative sum of those demands with unit coefficient budget
therefore gives an integer lower bound of at most 16. The remaining
2,423 clauses admit the tested assignment with the first 27 choices
true and all other choices false. The analogous 28-choice assignment
leads to a propagation conflict. Those probes do not characterize all
assignments. This LP certificate concerns only the cover subsystem.

The new [threshold route](../../native_sat/threshold.cpp) handles
repeated choices with a forward sequential upper bound. The
[synthetic tests](../../tests/test_native_windows.py) include a case
with ten demands, three uses per input and three available selections.
Ceiling division requires four. The proof used 4,721 additions.
There is no measured public-instance gain from this route yet.
General weighted cutting planes and comparator network reasoning remain
open. The scheduling input has 5,515,300 ternaries and exceeds the
150 MB frontend gate. Its early return tells us little about the
underlying obstruction.

## Why changing the symmetry screen alone cannot help these eight cases

The six sorting-network and allowable-sequence cases in 1.1 and the
two allowable-sequence cases in 1.2 all exceed 8 MB. Changing only
the [Python screen](../../native_sat/rewrite/run.py) would still leave
the [native index](../../native_sat/rewrite/rewrite.cpp) limited to
1,200,000 literals. Six inputs already exceed that number in clauses
alone. On the two smaller inputs, counting nonzero DIMACS entries
after checking the 1.1 hashes gave 1,707,844 literals for
`d5949f26` and 2,714,734 for `a78606fd`. A partial index would need
a separate complete check of each proposed permutation on the input.
The symmetry gates and overlapping-action compiler remain unchanged.

## Sparse modular proofs

The original sweep already chose breadth-first order. Reversing any
complete order leaves all hyperedge spans unchanged. Atlas now compares
the original order with degree-ordered breadth-first and depth-first
traversals from every root on sparse components. The score is the sum
of actual hyperedge spans. Ties keep the incumbent. The sweep itself
and its size formula are unchanged.

| Synthetic ternary tree with sibling cliques | Original BFS additions | Selected additions |
|---|---:|---:|
| 13 rows | 1,611 | 1,179 |
| 121 rows | 85,131 | 24,651 |
| 253 rows | 356,171 | 55,643 |

The regression computes the BFS counts by the RR148 formula and
independently checks the selected LRAT proofs. The first two BFS counts
were also measured on the earlier binary. The complete Count examples
have permutation-invariant span sums. This search offers no global
minimum guarantee.

## Reproduction

From the repository root build the frontend and checkers using the
[native instructions](../../native_sat/README.md). The Linux replay
used GCC 11.5.0 with `-std=c++17 -O2 -DNDEBUG -DATLAS_FRONT_ONLY`, all native
C++ translation units except `domains.cpp`, and the repository-pinned
`lrat-check.c` compiled with `-O2 -std=gnu99`. The process address-space
limit was 1,800,000 KiB. Supply the four expanded files as
`<GBD ID>.cnf` in a cache. [replay.py](replay.py) checks their digests
against the original 1.0, 1.1 and 1.2 locks. It requires GNU time.

```sh
python3 -m np.benchmarks.atlas13.replay ./front ./check CACHE
python3 -m np.benchmarks.atlas13.check_cover CACHE/166e1e5a9f63fcf94ddae8533fa2a090.cnf
python3 -m unittest np.tests.test_native_windows np.benchmarks.atlas13.test_evidence
cd np/formal
lake build NPFormal.WindowHall
lake env lean NPFormal.lean
```

The exact cover check uses Python fractions and needs no optimization
library. The underlying LP basis was found with SciPy HiGHS and solved
again over the rationals. A [separate plan](LONG.md) reserves the next
comparison for other family labels.
