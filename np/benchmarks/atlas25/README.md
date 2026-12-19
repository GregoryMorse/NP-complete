# Atlas 2.5 · Packing overlapping windows

The [retired superpermutation input](https://benchmark-database.de/file/e4058a36518bf65fac7b0b866f139235)
asks for **another** 33-letter cover beginning with `1234`. Its last
clause rules out the one that works. The standalone frontend derived
UNSAT in **60.4 ms**. Independent LRAT replay took **100.7 ms**.
The [six original arms](../atlas20/panel/RESULTS.md) all timed out.
This is a targeted result on a known input.

[Run records](results.json) · [Native code](../../native_sat/packing.cpp) ·
[Lean lemmas](../../formal/NPFormal/OrderedPacking.lean) · [Strict replay](strict.py)

## What the CNF says

The [encoding audit](study.py) accounts for the 3,959 clauses. The
first 132 bits specify 33 four-letter positions with 198 pair
exclusions. The 24 required patterns have 30 possible starts apiece.
A tree of 3,720 binary implications connects the 720 placement choices
to the letters. Sixteen units fix the first four positions. The last
clause has one literal for each of the 132 bits.

Removing only that clause yields this checked model projected onto letters.

```text
123412314231243121342132413214321
```

All 24 four-letter permutations occur. The zero-based starts without a
permutation are 4, 9, 14, 15, 20 and 25. Removing just the units instead
yields `213421324132143212341231423124312`, which respects the blocker.

Why does the proof establish uniqueness at the word level? For every
pattern and start, the audit verifies that its positive implication
closure reaches exactly its four required letters and no other placement.
The union of closures of a set of consistent placements therefore
satisfies the implication trees. Every normalized cover different from
the blocked one would give a model by choosing its placements and
assigning its letters. The checked refutation excludes that possibility.
This does not count assignments of auxiliary variables.

## RR168 · A Hall bound for first occurrences and group ends

Suppose there are P demands with one ordered row of M possible starts
per demand. Pick the first true start of each row. Neither the original
placements nor actual occurrences of the same word have to be unique.
The compiler checks all same-slot exclusions between distinct rows by
binary implication paths. If even one directed transition from a row
to another in the next slot lacks such an exclusion, the two rows are
placed in the same group. Take the transitive closure. The resulting G groups
satisfy one condition. Consecutive selected starts belong to the same group.

For each group take its rightmost selected start and reserve the **next**
slot. A selected start there would be in the same group, contradicting
maximality. Reservations are distinct because starts are distinct. One
extra sentinel slot after all real slots handles the last group.
Consequently

```text
P + G <= M + 1
spare = M + 1 - P - G
```

Here P = 24, G = 6 and M = 30. The sixth reservation can use the sentinel.
Of the 31 extended slots, precisely one is neither a selected start nor
a reservation. This distinction matters if a pattern repeats. A slot can
be free of first occurrences even when a pattern actually starts there.

### Certifying this once for all search branches

1. Fresh prefix disjunctions mark each demand's first true occurrence.
   Reverse group suffix disjunctions mark the end reservation. The
   original row clauses and definitions imply at least one selection
   per demand and per group. Binary paths justify exclusions. A group
   end also implies that every member has been selected by that point.
2. With one spare slot, temporarily assume a later idle slot exists.
   Define two additional demands, the first idle slot and an idle slot
   with an earlier one. These demands are disjoint, and both exclude
   the original and reserved starts. With zero spare slots, assuming one
   idle slot supplies the single additional demand instead.
3. In either case M+2 demands now compete for M+1 slots. One guarded
   call to [RR145](../../native_sat/dense_hall.cpp) discharges the
   assumption. Its derived unit is shared by the entire search.
4. Propagate and split the first unresolved slot over its available
   choices, including an idle choice. Trim each reason list backward.
   The case tree uses pure RUP. The definitions and Hall proof also use RAT.
   The frontend writes no partial proof on a miss. A SAT exit still
   requires the complete original input to accept the assignment.

The 30-start proof has 39,390 prelude additions, 107,291 guarded Hall
additions and 49 search additions. [Strict replay](strict.py) checks all
61,222 RUP steps, 53,612 non-vacuous RAT additions and 31,896 pure pivots.
For RAT it enumerates every earlier opposite-pivot occurrence. For RUP
it requires a conflict after ordered unit hints. The 7,460,975-byte
trace also passed the pinned `lrat-check`. Regenerating it on Windows
gave the same SHA-256 as Linux.

### Why the second gap matters

The lag-one compatibility graph consists of six rotation cycles. The
graph using **all** transitions of lag one or two is connected. The
stronger argument applies once the spare budget is zero. Then a run
cannot stop early because a gap is available only after a group's last
selected start. Each group must be one uninterrupted four-start run.

A run beginning `abcd` ends `dabc`. At lag two the next permutation
must start with `bc`. Of the two completions, `bcda` was already
used. The other is `bcad`. This operation returns to the original
entry after three runs, for example `1234 → 2314 → 3124 → 1234`.
It cannot visit six distinct groups. This explains the extra slot.
The native proof derives the contradiction using the input constraints
without a special rule for four letters.

The separate [Python enumeration](study.py) visits 16 prefixes with
29 starts and 281 with 30. It finds zero and one normalized covers
respectively. The shortened CNF drops the blocker and removes the last
start from each demand row, retaining all original implications. It
closes by propagation after the guarded Hall step. Any cover of length
at most 32 could be trimmed up to its first permutation window, relabeled
to begin with 1234 and padded at the end to length 32. That would give
a model of the shortened CNF. The contradiction and the checked length-33
model establish the minimum for four letters. The minimum and the word itself are not novelty claims.

## Controls and scope

| Input | Result | Search nodes | Solve ms | LRAT additions |
|---|---|---:|---:|---:|
| Original | UNSAT | 49 | 60.4 | 146,730 |
| Blocker removed | SAT | 47 | 47.1 | — |
| Pins removed | SAT | 118 | 64.2 | — |
| 29 starts, blocker removed | UNSAT | 1 | 43.0 | 134,058 |
| Signed renaming and shuffled clauses | UNSAT | 49 | 64.1 | 146,730 |
| Common slot order reversed | UNSAT | 49 | 60.6 | 146,730 |

The previous frontend at 5b86157 and the new one with `--no-packing`
both returned UNKNOWN. Reversal initially exhausted the search budget.
Binary closure from the input units now orients the common time axis
toward the more constrained end, recovering the original proof hash.
Timings are individual process wall times, excluding independent checks.
The [runner](measure.py) used one Linux CPU, a 1,953,125 KiB per-process
address-space cap and a 30 s limit per standalone solve.

[Setup-time controls](controls.py) encode four unit jobs from two
classes. Changing class requires one idle slot. For five and six slots
we tested all 32 and 64 subsets of unavailable starts with signed
variable renaming and shuffled clauses. All cases matched exhaustive
scheduling, comprising 15 checked models and 81 LRAT refutations
verified with both checkers.

The native recognizer expects distinct variables in aligned rows and
tries one eligible width between 4 and 40. It handles zero or one
spare slot, at least two groups and implication paths up to 64 edges.
Independently shuffled starts within each row can hide the structure.
Work limits apply to recovery, proof production and branching. Search
can still grow exponentially. General asymmetric TSP, arbitrary setup
times and unconstrained shortest superstring are outside this result.

[Lean](../../formal/NPFormal/OrderedPacking.lean) proves first-occurrence
existence and uniqueness, disjoint union of slot injections, the
sentinel and idle-slot obstruction via Hall, and the period-three
identity. It assumes the selected starts, group closure and maxima
for the packing lemma. The C++ extractor and proof serialization are
checked experimentally.

## Controller

The [planning extractor](../../native_sat/planning.cpp) signals
`c transport-ready` only after orienting the wire path, checking both
endpoints, checking the per-action maps and bounding segment lengths.
At the original discovery deadline the watchdog can give this process
up to **three seconds total**, always bounded by the overall limit.
It never shortens a longer original allowance. Use `--planning-ms 0`
in [route.py](../../native_sat/route.py) for the fixed-budget control.
The adaptive rewrite controller uses the same three-second cap.

On the [retired sliding puzzle](../atlas24/README.md), a one-second
frontend timeout became a verified SAT result in 1.984 s. The packing
case finished within its initial window on both runs and received no
extension. There is no claim of zero timing overhead on all other CNFs.

## Reproduction

Use an isolated working copy. Place the two decompressed original CNFs
in `cases/<gbd>.cnf`. The [2.0 input lock](../atlas20/panel/inputs.json)
covers `e4058a36` and the [0.8 lock](../atlas08/inputs1.json) covers
`53d23b2b`. Build the standalone frontend in a separate checkout at
5b86157 and copy that binary to `./prior`. Use an available CPU.

```sh
python3 -B -m np.native_sat.build --dependencies-only --fetch
python3 -B -m np.native_sat.build --frontend-only
gcc -O2 np/tmp/native-sat-v1/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c -o lrat-check
cp lrat-check np/tmp/native-sat-v1/
ulimit -v 1953125
taskset -c 36 python3 -B -m np.benchmarks.atlas25.measure
python3 -B -m unittest np.benchmarks.atlas25.test_evidence
(cd np/formal && lake build NPFormal.OrderedPacking)
```

The runner writes `results25.json` in the working directory. Checked
receipts are archived as [results.json](results.json). To retain a trace
run `np/tmp/native-sat-v1/atlas-front --lrat input.cnf answer.lrat`
with a new destination. UNSAT has exit code 20. Replay it with
`./lrat-check input.cnf answer.lrat`.
