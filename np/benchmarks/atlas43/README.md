# Atlas across seven Main Track years

**All three Atlas configurations verified 40 of 120 inputs.** They agreed
on 31 solves. Each pair covered 46 and the three together covered 49.
Those 49 require hindsight. No single configuration reached that number.

[Full scores and Pareto tables](RESULTS.md) · [Interactive chart](pareto.html) ·
[Primary plan](PLAN.md) · [Memory and routing protocol](SECONDARY.md)

Download `pareto.html` and open it locally. It works offline. Filter by
year, original status, previous input locks or family. Select a backend
to see its own misses, or use the shared view to count only inputs lost
by all three. Expand any family to see its full GBD identifiers and times.

## Where the losses are

| Atlas 3.5.1 with the new proof window | SAT | UNSAT | Verified | PAR-2 sum | Model checks | Proof checks |
|---|---:|---:|---:|---:|---:|---:|
| CaDiCaL 3.1.0 | 18 | 22 | 40 | 9,992.89 s | 23.46 s | 16.65 s |
| Kissat 4.0.4 | 18 | 22 | 40 | 10,033.32 s | 145.40 s | 105.71 s |
| AE-Kissat-MAB | 17 | 23 | 40 | 10,077.06 s | 27.16 s | 198.11 s |

Only successful checks contribute to those last two columns. Kissat
also produced an UNSAT answer on `958fd8bd` that exceeded the 180 s
proof-checking limit and scored a miss. CaDiCaL verified that input.
Every solve had a checked model or proof. No incompatible answers surfaced.

**The first research priority is verification and equivalence.** Of 71
shared misses, 18 came from [ten related labels](RESULTS.md#exploratory-groupings)
with 22 inputs. Fifteen of the 18 are labeled UNSAT. On 11 of the 18,
all three solvers timed out without a memory kill. These 11 include ten
labeled UNSAT inputs. Start there with a circuit census and matched
verification controls, including the four already solved cases. Check
whether actual gate sharing and short equivalence proofs explain any of
the misses before building another rewrite. A family label alone cannot
establish that a formula has the required encoding.

Scheduling and allocation contributed eight shared misses among 16
inputs. Only two of the eight are labeled UNSAT. Both groups are
exploratory, defined after scoring. In the exact GBD labels, hardware
model checking and scheduling tie at four misses each, from four and ten
cases respectively. The largest six labels account for 20/71 misses.
Another 39 labels contribute one miss each. A single specialist pass
would need to transfer across labels to reach much of this sample.

**SAT is the stronger lead for backend selection.** On 18 inputs the
configurations differed on whether they earned credit. Fifteen were SAT.
Of the nine answers available elsewhere but missed by CaDiCaL, seven
were SAT. CaDiCaL led on summed PAR-2 by just 40.43 s over Kissat,
less than the penalty for a single timeout. Keep CaDiCaL as the default
and validate any selector on separate inputs with multiple seeds.

## What extra resources bought

* The [fixed size rule](SECONDARY.md) would choose Kissat for nine
  inputs and CaDiCaL for 111. Looking up the recorded arms gives 41/120,
  9,904.00 s PAR-2 and eight memory kills. The only added solve against
  CaDiCaL was `aff1b7e4`, a 127-million-clause coloring input. Kissat
  solved it in 31.11 s. Checking the model alone took 105.82 s.
  This projection is sensitive to one case. No automatic router shipped.
* Sixty of the 71 shared misses timed out on every arm. Five exhausted
  memory on every arm and six had both kinds of failure. In the separate
  [12 GB replays](RESULTS.md#size-rule-and-memory-replays) of all 22
  memory kills on 12 inputs, 18 timed out and four still exhausted
  memory. None verified an answer under the same 60 s solve limit.
* The 100 ms discovery window expired 89 times across 32 distinct
  inputs. The [longer screen](screen.py) gave just these cases 2 s
  for discovery. The original build returned 30 unknowns, one timeout
  and one crash. The repaired build returned no new decisions either.
  Keep discovery at 100 ms. Across all 318 frontend misses in the main
  run the median elapsed time was 37.29 ms.

## Proof completion and the two unknown labels

A committed proof can now use up to 5 s total frontend time, bounded
by the outer deadline. The [retired Tseitin replay](late.json)
`5f686105` finished in 2.23 s and checked in 9.69 s. Its 9,740,740
additions and 701,872,667 bytes match the [previous proof](../atlas42/diagnostic42.json)
by SHA-256. Study 42 keeps its original score.

In the 120 cases, each arm had one proof extension on `21415e80`,
which finished in under 150 ms. The previous 1 s window would already
cover that time. A separate dense-support extension on `d2ec1de1`
in every arm spent 479–487 ms and handed off to CDCL, which found SAT.
Neither effect establishes a score increase from the 5 s change.

All three arms made the same 14 frontend decisions, one SAT model and
13 LRAT proofs. Nine of those 14 inputs matched earlier locks. The
five others are three graph-coloring and two clique-coloring inputs.
All 13 distinct proofs were reproduced by digest and checked again
with [the strict verifier](../atlas33/strict.py), covering 498,801 RUP,
144,807 non-vacuous RAT and 100,533 vacuous RAT steps.

| Original GBD label | GBD | Path | Verified answer | Additions | Solve across arms |
|---|---|---|---|---:|---:|
| unknown | `110f8eb8` | colour-hall | UNSAT | 123,321 | 81.7–82.5 ms |
| unknown | `21415e80` | colour-hall | UNSAT | 198,066 | 146.9–148.7 ms |

The label describes the pinned database snapshot. We make no claim
of priority. The other 13 unknown labels remain unverified here.

## Post-score fix in 3.5.2

In the long-screen diagnostic, `11f7856b` (Stedman triples) crashed in
`Walk::advance`. In the primary run the frontend hit its time limit on
all three trials and AE subsequently verified SAT. The failure was
independent of the longer deadline for writing a committed proof.

A cycle in the union of guarded arcs can reach the negation of every
starting literal. The old code then took the empty side of a partition
and accessed the first switch on an empty vector. [The fix](../../native_sat/flow.cpp)
selects the smaller nonempty boundary and rejects an empty cover.
The [four-variable controls](../../tests/test_native_domains.py)
reproduced the crash in the original binary on both satisfiable and
unsatisfiable input. The fix passes the two-model formula to CDCL
and proves its UNSAT neighbor in both LRAT and DRAT.

A [separate replay](corrected.py) of all 120 inputs on both machines
using the repaired frontend and a 2 s discovery window kept the
14 decisions and all 13 proof hashes. It returned 105 unknowns including
`11f7856b`, plus one timeout on `a5fc113e`. No backend was run in that
replay. The primary table remains the frozen 3.5.1 measurement.

## Scope and reproducibility

This is a retrospective, unstratified sample from 2020–2026. The
[selection](selection.json) records the source tables, exclusions,
prior locks and full GBD IDs. The [selector](select_cases.py)
kept 2,439 of 2,800 entries before deduplication, excluding cryptographic
and ambiguous targets. Multi-year repeats have more chances to enter.
Thirty selected inputs match earlier locks. The other 90 have no match
in those locks, which cannot guarantee novelty. This study uses one seed,
a short cutoff and no stock-only controls. It measures the complete
Atlas configurations under this budget. It cannot establish an
incremental gain over stock CDCL or predict a full-year ranking.

The protocol and runner were committed in `71b7043` before fetching
the selected CNFs. The secondary plan followed in `28de46a` before
retrieving per-arm outcomes. Each trial ran in a separate 4 GB decimal
cgroup with swap disabled. Each input stayed on one physical core for
all three arms, in deterministic shuffled order. The 60 s solve budget
includes discovery. Backend proofs were binary with cache advice.
Structural LRAT was text. Original-CNF model checking and proof replay
are separate from solve time. The resource and timing details are in
[the plan](PLAN.md).

For an offline check from the repository root, run

```sh
python -B -m np.benchmarks.atlas43.report
python -B -m unittest np.benchmarks.atlas43.test_panel
```

The [binary and source pins](freeze.json) bind both input locks
([0](inputs0.json), [1](inputs1.json)) to the measured trials
([0](measurements0.json), [1](measurements1.json)). The [runner](run.py)
uses Linux cgroup v2 and the pinned tools. To repeat the primary run,
use its frozen revision in two separate clean trees. Build the matching
tools as in [study 26](../atlas26/build.sh). Run the module with `freeze`,
then `fetch 0` and `run 0` in one tree and `fetch 1` and `run 1` in
the other. Compare the input and tool hashes before comparing timings.
The auxiliary modules consume the original shard layout in the working
directory. [Memory](memory.py), [strict replay](replay.py) and [screen](screen.py)
use the frozen frontend. The corrected run points to a separate
`fixed/` build from `035219e`. All archives here have shard suffixes.
The logs retain hashes and checks. Large CNFs and proof streams can be
regenerated and are omitted from the repository.
