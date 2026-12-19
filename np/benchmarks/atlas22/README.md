# Atlas 2.2 · Recovering choice constraints and diagnosing bounded plans

The standalone frontend can now find three more kinds of witnesses using
binary implications. Both retired Cube cases still return **UNKNOWN**.
A separate search explains both obstructions and produces longer walks.
That search has no LRAT emitter and receives no solver credit.

## RR162 · Three uses of a signed implication path

A binary input clause `(-a b)` supplies the arcs `a → b` and
`-b → -a`. A path from a row literal `x` to `-y` proves that choosing
`x` excludes `y`. [The index](../../native_sat/implications.hpp)
uses breadth-first search with the original input clause IDs. It can
traverse primary and auxiliary variables in either polarity. It needs no
counter layout or numbering convention.

* [Component Hall](../../native_sat/components.hpp) admits mandatory
  singleton rows, unequal domains and equal-width rows in this pass.
  Within-row mutexes are irrelevant to the slot graph. Each component
  must still pass the full cross-row clique check before it represents
  a resource.
* [Clique Hall](../../native_sat/dense_hall.cpp) looks for mutually
  conflicting rows on a common palette. When the complete set of rows
  overlaps, [the proposer](../../native_sat/discovery.cpp) tries the
  largest eligible disjoint width bucket. A row outside that bucket can
  still provide implications.
* [Finite fields](../../native_sat/field.cpp) use paths between values
  **within** the same row to recognize a one-hot variable. The fields
  have orders 2, 3, 5, 7 and 11. Table elimination needs only the
  original row disjunctions and forbidden tuples. Its UNSAT trace has
  no implication prefix. On SAT, the selected digits and units seed
  propagation in the binary fragment. An inconsistent trial is rolled
  back before trying the opposite sign. Every clause in the original
  formula must pass the final model check.

On the Hall paths every missing cross-row exclusion has one RUP addition
with the ordered edge IDs as hints. The proposer can project more edges
than the final witness uses. It replays the prefix before materializing
a temporary formula, then writes the prefix only if a Hall refutation
succeeds. The ordinary Hall proof continues from the resulting clause
IDs. The existing [impliedHall theorem](../../formal/NPFormal/MatchingDiscovery.lean)
and the new [oneHot theorem](../../formal/NPFormal/PlanningProjection.lean)
prove the logical interfaces.

This is a bounded search. The extra Hall scan permits at most 32,000
variables, 100,000 clauses and 16,384 nonbinary literal occurrences.
The complete partition uses at most 512 rows. The alternate bucket
search uses widths 3 through 80. The index has three million work units.
The field recognizer requires disjoint rows covering variables in
width-three and larger clauses. Binary-only auxiliaries are allowed.
These filters, greedy row selection and testing one field model can
all lead to UNKNOWN. Use `--no-discovery` to disable both RR160 and
these additions in the standalone frontend.

### Paired results

[120 invocations](projection.json) on Linux compare the frozen Atlas 2.1
frontend from `8ee9963`, the current frontend with discovery off, and
the default 2.2 frontend. All use `--lrat` without CDCL. The previous binary
and checker digests match [the Atlas 2.1 archive](../atlas21/replay.json).
Every nonempty proof passed `lrat-check`. Each SAT assignment was checked
for totality and clause satisfaction against its own input.

| Inputs | Cases | 2.1 | 2.2 discovery off | 2.2 | Evidence for 2.2 |
|---|---:|---:|---:|---:|---|
| Constructed nonuniform slots | 3 | 0 | 0 | 3 | 3 LRAT |
| Constructed palette cliques | 3 | 0 | 0 | 3 | 3 LRAT |
| Constructed finite fields | 30 | 0 | 0 | 30 | 15 LRAT, 15 models |
| Retired perfect matching | 2 | 2 | 1 | 2 | Identical proof digests to 2.1 |
| Retired Cube planning | 2 | 0 | 0 | 0 | Empty traces |

The [constructed inputs](../../tests/test_native_projection.py) use
sequential counters, three-edge paths and mixtures with direct exclusions.
Variables are renamed, signs flipped and clauses shuffled. The Windows
tests also cover one removed exclusion, equal demand and supply,
inconsistent auxiliary units, DRAT, and a path through a primary variable
with no auxiliary variables. The four public cases come from the retired
[2.0 panel](../atlas20/panel/inputs.json). The other 13 downloads timed
out on this replay. No new public solve or held-out gain is claimed.

## RR163 · Why both Cube plans fail

[446faa67](https://benchmark-database.de/file/446faa6735e7611dddf64e64162d0156)
and [047c92e7](https://benchmark-database.de/file/047c92e7c0a36a23d8107f4313517719)
both encode 17 moves with a restricted second phase. The [decoder](decoder.py)
uses signed clauses and overlaps between adjacent layers. It does not
assume consecutive variable numbers. The [record](study.json) contains
both sets of extracted coordinates and move sequences.

| Quantity | 446faa67 | 047c92e7 |
|---|---:|---:|
| Original variables / clauses | 3,090 / 62,778 | 3,066 / 62,609 |
| Normalized EO widths 6, 4, 3 | 17, 72, 6 | 17, 68, 6 |
| Turn choices by layer | 10 × 18, 1 × 12, 6 × 10 | 9 × 18, 1 × 12, 7 × 10 |
| Intermediate pins | 48 after 11 moves | 48 after 10 moves |
| Initial edge / corner permutation parity | even / even | odd / odd |
| Reachable goal pairs in the relaxation | 190 / 190 | 190 / 190 |
| Prefix budget / suffix budget | 11 / 6 | 10 / 7 |
| Distinct eligible forward states | 2,818 | 226 |
| Distinct backward states within budget | 146,635 | 883,485 |
| Common states | 0 | 0 |
| Minimum restricted suffix with that prefix budget | **9** | **12** |
| Replayed walk length | 20 | 22 |

### What the clauses say

Each of the 17 layers has a six-way face clause and six exact-one
clauses of the form `(-face turn1 turn2 turn3)`. The 119 raw rows
become 95 and 91 rows of width at least three after unit propagation
and signed equivalence merging. These are action selectors. Each face
copies 84 unaffected bits and each of its three turns transports the
other 60. Complementary guarded ternaries certify each signed equality.
Repeated copies align the coordinate frames. The 18 resulting permutations
agree across all layers. Each adjacent layer pair already has nine binary
face exclusions, including all six repeated faces. All excluded face
pairs commute in the recovered permutations.

Grouping bit positions by the faces that move them gives twelve six-bit
edge locations and eight nine-bit corner locations. Transport around each
location induces two or three orientations respectively. The decoder
checks that the 24 oriented values per type are distinct, both initial
orientation sums vanish modulo their respective orders and every turn
preserves the sums and joint permutation parity. Each longer walk was
also replayed on all 144 original aligned bits. The endpoints are
reachable with the recovered moves.

[The pair test](study.py) propagates the simultaneous positions and
orientations of each pair of pieces under one common move per layer.
It retains the unit-based move restrictions and the pins on occupied
locations. Different pairs may choose different sequences. All 190
goal pairs survive on each instance. This rules out a refutation by
this particular pair projection. Stronger planning consistency that
also tracks action history or interactions among pairs remains open.

### The phase boundary

For the full-state diagnostic, relax the first phase to **at most**
11 or 10 arbitrary face turns. Drop the intermediate pins, adjacent
move exclusions, centre side conditions and all other pruning clauses.
Keep only the fixed endpoints and the ten allowed suffix moves, again
permitting early stopping. Every original model would induce such a walk.

The suffix moves preserve two edge orbits of sizes eight and four.
Transporting each slot's zero orientation within its orbit makes every
suffix move preserve orientation. At the cut all orientations must be
zero and the four designated edges must occupy their own orbit.

[The search](plan.cpp) builds two breadth-first distance tables from
the solved projection. One combines 2¹¹ edge orientations with 495
possible four-edge masks. The other combines 3⁷ corner orientations
with the same masks. The final orientation is determined by the sum.
The program verifies the zero and one-step inequalities on every entry.
A prefix with fewer moves left than either bound cannot reach the cut.
At the cut, the two eight-slot permutations and one four-slot permutation
fit in 56 bits. Set membership compares exact keys.

The first run contracts same-face products and orders commuting turns.
The second permits **all** adjacent moves, retaining only the distance
bounds. Both runs produce identical forward sets and equal backward
set sizes. In the unrestricted-order run the prefix search visits
11,298,781 and 712,315 nodes. Neither forward set intersects the
corresponding reverse ball. Extending every eligible cut state in
increasing restricted depth gives first meetings after three and five
extra moves. The walks are checked on all original aligned endpoint
bits, independently of the packed join keys. Both diagnostics together
took 5.22 s and 47,968 KiB peak RSS on one Linux CPU, including the two
enumerations and pair tests.

These minima concern **the restricted suffix at a fixed prefix budget**.
They do not give unrestricted Cube distances or prove that a longer CNF
with additional pruning clauses would have a model. [Lean](../../formal/NPFormal/PlanningProjection.lean)
proves projection, reverse reachability, splitting, the preserved-coordinate
test, distance pruning and disjointness given coverage. Clause extraction,
table generation and exhaustive coverage are still executable checks.
The next proof target is a checkable certificate for the empty intersection.

## Reproduction

Run offline tests from the repository root. They regenerate the constructed
input digests, compare the paired records, check the invariants and replay
both walks on the saved coordinates.

```sh
python -B -m unittest np.benchmarks.atlas22.test_evidence
python -B -m np.native_sat.build --frontend-only
python -B -m np.native_sat.build --dependencies-only --fetch
python -B -m unittest np.tests.test_native_projection
(cd np/formal && lake build NPFormal.PlanningProjection)
```

For the full replay use a fresh working tree, Python 3.12 and the GCC
11.5 wrappers from [the Linux setup](../atlas13/build_long.sh). Build
`old/bin/atlas-front` from `8ee9963` and the current standalone frontend
and proof checker as above. Put the four decompressed inputs from
the [lock](../atlas20/panel/inputs.json) under `cases/<gbd>.cnf`
for both `perfect-matching` and `rubikcube`. The two drivers check the
input hashes. Keep assertions enabled. Use an available CPU in place of
36. Compare the resulting records with the archived JSON in this directory.

```sh
ulimit -v 1953125
python3 -B -m np.benchmarks.atlas22.measure --generate
taskset -c 36 python3 -B -m np.benchmarks.atlas22.measure
"$CXX" -O3 -std=c++17 -Wall -Wextra -Wpedantic np/benchmarks/atlas22/plan.cpp -o plan
taskset -c 36 python3 -B -m np.benchmarks.atlas22.study
```
