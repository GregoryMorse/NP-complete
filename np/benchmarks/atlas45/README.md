# Atlas 3.6 experiments on verification and search

**Keep the stock backend settings and both rewrites offline.** The
wire experiment produced checked equivalences but no additional
verified solves. The two arithmetic implementations passed local
proof checks but left both original multiplier miters unresolved.
Target phase mode 2 is worth a separate arm in a fresh mixed sample.

[All measurements](RESULTS.md) · [Artifact hashes](receipts.json) ·
[Prior circuit census](../atlas44/README.md)

## RR201. What iterated sweeping adds

The [seven circuits](inputs.py) are the five proposed verification
targets plus the two multiplier miters as arithmetic controls. Four
arms ran at seed zero on the same core per input, in hash order.
CaDiCaL 3.1.0, Kissat 4.0.4, one topological RUP pass followed by
CaDiCaL, and the full prototype followed by CaDiCaL all timed out
on all seven inputs. The **28 timeouts** include setup. An UNSAT
result required a proof checked against the unchanged source.
There was no evidence of an end-to-end benefit at 60 seconds.

| Input | What the comparison showed |
|---|---|
| `8e1f70e5`, `d4256f75` | Both prototypes proved the same 41 and 38 merges. The combined Kissat trace already connected 36 pairs in each. Only seven links lay outside that closure. |
| `f626408e` | The full pass found 67,772 links vs 63,138 by RUP alone. Its 4,634 additional merges reduced the backend input by just 508 further clauses. Full preparation took 4.28 s. |
| `594129eb` | The shared propagation budget ran out after 31 attempts with branching. Only one merge survived, versus four without branching. |
| `b7f30726` | Our bounded run stopped at 2,038 links. The [separate exhaustive check](depth.py) found that Kissat congruence already connected **all 72,679** structural duplicates among 168,658 depth-one AND outputs. Even projecting all of them and deduplicating leaves 466,627 clauses. |
| `c7449e5b`, `0811f761` | Zero merges on the first. Splitting raised the second from 20 to 40. |

The full run accepted **no merges after the first pass**. The first
pass already uses earlier merges immediately. Subsequent visits could
only recover new matches if a later equality, extra proof premise or
refined grouping enabled one. The prototype does not deduplicate
distinct input clauses with the same projected image. Clause counts
therefore measure the actual backend input, not a fully simplified core.
The depth-one count above is an additional offline diagnostic.

### Procedure and guardrails

* [The C++ prototype](sweep.cpp) reuses the immutable study 44
  gate extractor and the two 256-pattern input streams. It keeps
  one topological representative of each nonconstant signature up
  to complement, and hashes signed gate definitions on current
  representatives. A merge changes the representative used by every
  subsequent fanin lookup. Both directions must be proved first.
* Each direction first tries unit propagation with the actual
  DIMACS clauses, root reasons and previously emitted RUP clauses.
  The full variant then splits on nearby unassigned fanins, searching
  at most 32 branch nodes per pair to depth six. It propagates in the
  global formula, avoiding any proof assumptions about cone extraction.
  A conflict yields a backward-sliced RUP proof. Two proved children
  yield the parent by two hints. Earlier results, including valid
  one-way consequences of failed pairs, can help later probes.
* Up to 64 unsuccessful speculative probes provide partial assignments
  per pass. The implementation completes their free inputs and simulates
  the DAG in parallel before retrying. These are heuristic refinements,
  not certified counterexamples to the whole CNF. On the two sorting
  inputs, 44 of 53 sampled completions distinguished the sampled pair.
  The extra word filtered 49 repeated probes. Candidate filtering can
  miss a valid merge but never certifies one.
* The size gate rejects above 1.25M variables or 3M clauses, excluding
  both large software controls from study 44. There are up to four
  passes, 120,000 attempts, 150M units of propagation work and a
  380,000-addition stopping check before the next gate. Projection can
  add further steps. Stop speculative checks after 32 such probes with
  zero successes or 4,096 probes total. Structural checks may continue.
  These are work caps. Discovery itself can take seconds.
* A signed implication chain justifies every changed clause by RUP.
  Tautologies disappear. An ID map supports the existing native LRAT
  joiner. The [independent replay](verify.py) reconstructs the signed
  substitution, checks both implications per link and replays all
  **1,113,862** RUP additions across the 14 preparations. It also checks
  retained IDs, the image of each input row and the output file.
  A no-merge run discards its temporary clauses and uses the original
  CNF. [Initial](replay.json) and [repeat](checked.json) runs matched
  on every proof digest and count. The repeat uses a Windows-compatible
  temporary-file iterator. [Small controls](test_tools.py) verify SAT
  model expansion, corrupted-map rejection and a complete joined LRAT
  refutation of an XOR reassociation miter.

### What the Kissat comparison measures

[observe.py](observe.py) builds a **separate** diagnostic Kissat,
logging external signed literals at the sweep-equivalence and
congruence-merge counters. This run uses the same seed and 60 s,
without proof output. The timed stock arm uses the original pinned
binary and binary DRAT. The diagnostic includes extension variables,
which required relaxing an initial input-only ID check. All seven
diagnostic processes reached the external deadline.

[links.json.gz](links.json.gz) preserves the signed events and Atlas
merges. The overlap calculation uses transitive closure, separately
and jointly, including extension variables. It counts links inferred
from the history, even if a substitution later disappears. Other
Kissat passes can also imply equivalences. The instrumented run
cannot establish exactly which links were live at a particular
conflict of the stock run, or why the remaining problem was hard.

## RR202. Target phases on the known UNSAT slice

[Study 43](../atlas43/README.md) contains 57 known UNSAT inputs,
including two clique-coloring inputs resolved in that study, and 13
still unknown. The [backend-only comparison](target.py) includes all
57, even cases solved by the Atlas frontend in the original sample.
Seeds 0 and 1 reverse arm order per case. Both arms use binary LRAT
with cache advice. A solver answer counts only after independent
replay.

| CaDiCaL setting | Verified / 114 | Timeout | OOM | PAR-2 s | Check s |
|---|---:|---:|---:|---:|---:|
| Default | 19 | 85 | 10 | 11,708.38 | 45.61 |
| `--target=2` | 18 | 86 | 10 | 11,895.57 | 53.38 |

Target 2 gained oddball weighing at seed 0 and cellular automata at
seed 1. It lost oddball weighing at seed 1 and both seeds on
`at-least-two-sol`. Each setting solved ten distinct formulas at
least once. All 37 UNSAT answers verified.

Combining these totals descriptively with the [common SAT seeds](../atlas44/RESULTS.md#common-seeds-across-all-50-sat-inputs)
gives **57/214 vs 52/214** for target 2 versus default, with about
303 seconds less PAR-2. This reuses the SAT results that selected the
option. The SAT and UNSAT runs also took place separately. A one-trial
UNSAT deficit does not establish a general penalty, and the pooled
advantage is not an unbiased estimate of improvement.

## RR203. Local column normalization

[cuts.cpp](cuts.cpp) enumerates candidate signed half and full adders
on shared two- and three-input cuts. [columns.py](columns.py) keeps
one checked implementation per sum output and arity. Each valuation
must force the proposed low bit and carry by RUP on original clauses.
The recognizer's interpretation of a gate is never a proof premise.

For two cells with the first sum entering the second, keep the second
low bit and compress the two carries with XOR and AND. The carries
have equal weight. For input total N, final low bit s and carries a,b,

```text
N = s + 2(a + b)
  = s + 2(a XOR b) + 4(a AND b).
```

A negative connection may complement all pins of a full adder.
The same shortcut would be incorrect on a half adder.
[ColumnCounts.lean](../../formal/NPFormal/ColumnCounts.lean)
proves the arithmetic, regrouping and the disagreement argument.
The executable recognizer and proof generator are tested separately.

Each sorted signed support of at most five distinct inputs gets
canonical count bits. Truth-table definitions use fresh RAT pivots.
Opposite rows resolve tautologically. Branching on the support and
resolving back proves each signed bit equality in both directions.
For a three-input group only the two low bits are needed. This is
bounded enumeration, exponential in support size.

| Original miter | HA | FA | Linked groups | Bit equalities | RUP + RAT steps |
|---|---:|---:|---:|---:|---:|
| `c7449e5b` | 467 | 287 | 443 | 2,721 | 198,294 |
| `0811f761` | 620 | 283 | 641 | 3,552 | 209,476 |

There are three different proof claims.

1. [Original prefixes](columns.json) passed a separate step-by-step
   check, including all opposite RAT targets and RUP hints. They
   stop after local bit equalities.
2. In two **extended** formulas, the reference tables are given as
   input clauses. A fresh selector disjunction requires at least one
   disagreement. Both challenges were refuted and checked with
   `lrat-check`. This checks the links on the extended inputs.
   A separate small test refutes a complete reassociation miter
   from its unextended input.
3. [Timed trials](extend.json) tried both keeping only new table
   consequences on original variables, and exposing all new reference
   definitions with the bit equalities. Both keep every input clause.
   All four trials timed out. No canonical bit received links from
   two distinct original outputs. The keys are literal-based, so
   aliasing, different partial-product encodings and different grouping
   can separate mathematically identical sums.

**No full multiplier refutation was obtained.** Before enlarging the
tables, measure whether aligning signed primary inputs and partial
products creates shared weighted sums across the two implementations.
A useful gate for another timed run would be a proved connection across
the two sides of the actual output comparison.

## Reproduction and limits

All 260 scored trials used a 60 s solve cutoff and separate proof
checking, with 4 GB decimal per process and swap disabled. Circuit
trials used text LRAT for CaDiCaL and a 180 s checking limit.
Runs used idle cores on two Linux hosts at low priority, with an
aggregate memory allowance under half of each host. Repeated inputs,
one circuit seed, and retrospective selection limit generalization.
No new blind instances or production defaults were used.

Regenerate the tables and audit signed overlaps from the repository root.

```sh
python -B -m np.benchmarks.atlas45.report
python -B -m unittest np.benchmarks.atlas45.test_evidence np.benchmarks.atlas45.test_tools
(cd np/formal && lake build NPFormal.ColumnCounts)
```

Native controls require g++, CaDiCaL, lrat-check and the native rewrite
joiner. The latter is built with `python -B -m np.native_sat.rewrite.build`.
For timing, use clean Linux workspaces with the [study 43 pins](../atlas43/freeze.json),
the source archives and GCC flags from studies 26 and 43, systemd user
cgroups and the checkout root as working directory. Commands below use
the module prefix `python3 -B -m np.benchmarks.atlas45.` before each name.

* On each host run `inputs s` then `target s` with shard number s equal
  to 0 or 1. Save each target.json with the shard number suffix. The
  runner expects 20 idle physical cores starting at CPU 32.
* On shard 1 run `build`, `observe build`, `observe run`, `depth`,
  `compare run`, `verify`, `links`, `columns` and `extend run`.
  Allow seven nonoverlapping physical cores starting at CPU 54.
  Build the native joiner before `compare`. The unmodified reference
  solver binaries are checked against the prior freeze. Timing and the
  number of events observed before timeout may vary.
* [Receipts](receipts.json) cover the measurements and compressed
  pair archive transferred from the runs. CNFs, binaries, full traces
  and trial scratch data are regenerated by the scripts. Use fresh
  directories for reruns because individual trials support resumption.
