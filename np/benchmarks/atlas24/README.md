# Atlas 2.4 · Transition discovery on five retired inputs

The [standalone frontend](../../native_sat/frontend.cpp) went from **0/5
to 3/5** on a targeted replay. Two cases supplied verified models and
one supplied a Hall refutation. We selected these five inputs for
diagnosis after seeing their results. They provide no held-out estimate.

## Results

[Raw receipts and hashes](replay.json) · [Structural census](census.json) ·
[0.8 panel](../atlas08/RESULTS.md) · [2.0 pilot](../atlas20/panel/RESULTS.md)

| Input | Prior | Planning disabled | Current | Independent check |
|---|---:|---:|---:|---|
| [Automata synchronization](https://benchmark-database.de/file/b358bf7111086fd6d60b11c2f01465b8) | miss | miss | 25.6 ms | model, 123,981 clauses |
| [Sliding puzzle](https://benchmark-database.de/file/53d23b2b464a5c041114eb1f00cc4b81) | miss | miss | 1.949 s | model, 92,000 clauses |
| [Petri-net concurrency](https://benchmark-database.de/file/e823071e58960a155122139ab4d0f44a) | miss | 196.7 ms | 195.8 ms | 14,496 LRAT additions, 171.7 ms check |
| [Dining philosophers](https://benchmark-database.de/file/744199dff0b9d2fc6f3f5b73d0f924c1) | miss | miss | miss | UNKNOWN |
| [Minimal superpermutation](https://benchmark-database.de/file/e4058a36518bf65fac7b0b866f139235) | miss | miss | miss | UNKNOWN |

One process per trial, one CPU, Linux, 1,953,125 KiB address-space cap per
process, 30 s solver limit. Wall times include startup, parsing and the
native model check. Independent checking is outside the solve interval.
The [runner](measure.py) compares the standalone executable at b0efd64,
the new executable with `--no-planning`, and the default in that order.
It verifies a total assignment against every original clause in Python
or checks the proof with the pinned `lrat-check`. There is no CDCL
fallback in these 15 trials. A controller giving the frontend one second
will likely interrupt the puzzle. The earlier full-solver results stand.

## RR166 · One-way transitions and reset words

The [census](census.py) counts exact-one candidates of width at least
three, both directly and by binary-implication reachability. Guarded
copies require both signed ternaries. The binary-action count looks
for two positive choices each guarding at least two implications.
Split selectors are the four conjunctions of a pair of control bits.
Fanout counts binary consequences beyond the two defining inputs.
These measurements nominate candidates and do not establish actions.

The automaton has no paired copy gates. Its 1,521 positive binary rows
select one of two letters. The first step has 80 binary implications.
The remaining 1,520 steps use 121,600 ternaries. There are 780 pair
exclusions on the final 40 states. Each selected predecessor must
activate its image. A model may mark additional states.

[The extractor](../../native_sat/planning.cpp) connects actions through
their produced and consumed variables. It tries each terminal singleton,
pulling it backward through the letter with largest preimage. Ties
prefer the letter with larger image. The first candidate covered the
entire initial image. Assigning these preimages to the layers and one
chosen action per step satisfies the input. This greedy search can
miss an existing word. It supports up to 64 states per layer and 4,096
steps, with a work screen on target count times input size.

## RR167 · Reversible transitions and short separator proofs

The sliding puzzle has 32 complete four-way selectors. Every branch
implies 26 conjunctions of five equality tests and one boundary
condition. Each step transports 130 bits. Shared variables recover
the path of steps and unit implications orient it. A disjunction allows
17 goal times. We tried its last endpoint. Failure at this endpoint
alone could never establish UNSAT.

The extractor also accepts explicit positive action clauses with two
to four choices and signed copies. Each action must pair the same
wires exactly once. Byte tables apply each signed permutation in
either direction. A fully pinned internal state separates two searches.
Partial pins constrain the maps. The code handles up to 64 steps,
192 wires per layer and 32 steps between fully fixed states.
The original CNF checks all the gates, pins and other conditions after
reconstruction. The search can discard useful histories when two words
share a raw state and have different side constraints.

A 16+16 join ran past 500,000 distinct forward states at depth 15.
A **14+4+14** join stored 279,396 prefix and 153,123 suffix states.
Depth-first enumeration of the four middle moves from the smaller side
kept both frontiers below the limit. The run attempted 11,993,120
transitions including the outer layers, under the 80 million cap.
The actions, layout and endpoint are recovered from clauses. There is
no tile-specific move table, pattern database or dependence on a GBD ID.

### What the refuter checks

For short disjoint meets the frontend selects bits of each forward
state distinguishing it from all enumerated suffix states. It proposes
a clause forbidding that partial assignment. For every suffix word
it reconstructs a unit-propagation conflict under the selected bits.
Resolving the action cases against their input disjunction (or two
polarities of a control bit) proves the clause. It finally replays
the prefix words using the proved clauses to derive the empty clause.
Only a complete trace is published. There are no extension variables
or trusted reachability tables. The current proof limits include ten
steps per segment, 4,096 variables, 20,000 input clauses, 128 forward
and 1,024 backward states, and a 30-million propagation work budget.
Misses and exhausted budgets imply no verdict.

[Generated controls](../../tests/test_native_planning.py) use direct
actions or gates, shuffled variable and clause order, and a parity
preserved by signed permutations. The 12 paired controls yielded six
verified models and six pure RUP refutations with four cut clauses each.
The direct cases took 25, 361 and 425 additions at horizons 2, 5 and 6.
The gate versions took 35, 539 and 635. Tests also cover odd lengths,
a fully pinned intermediate layer, missing premises, switches and caps.
The public puzzle was SAT. The new UNSAT route has constructed evidence
only. The 17-turn Cube compiler is still a separate experiment.

**Checker control.** The pinned `lrat-check` verified all six traces.
It rejected a final hint replaced by an unrelated non-unit clause in
all six cases. It reported VERIFIED in all six when the final empty
clause's hints were removed altogether. [A strict Python replay](rup.py)
independently requires every hint before the last to be unit and the
last to conflict. It accepted the six original traces and rejected
all 12 mutations. This checker handles the simple pure RUP subset here,
including consecutive addition IDs. It does not check general RAT proofs.

[Lean](../../formal/NPFormal/TransitionSearch.lean) covers preimages,
reset witnesses, signed inverse maps, word concatenation, cut
incompatibility and discharging a covering row. The parser, C++
implementation and the LRAT checker remain outside these lemmas.

## Other encoding findings

* Petri-net concurrency encodes coloring. Every binary exclusion is
  aligned to one of 16 colors. The 322-vertex graph has 51,520 edges.
  Its complement consists of 161 disjoint pairs, so a maximum clique
  takes one endpoint of each pair. The old 800,000-clause screen
  missed the 824,642-clause input. [Clique Hall](../../native_sat/dense_hall.cpp)
  now uses the frontend's 1.5 million input limit and an additional
  eight million clause visits across viable widths. Seventeen full rows
  suffice. Both new arms emitted the same 668,722-byte proof.
* Dining philosophers has 1,124 implication-supported ternary choices
  versus 20 explicit. Of 24 split selectors, 12 have no extra binary
  consequences and the rest have just one across all four branches.
  They do not expose the simultaneous wire maps required here.
* Minimal superpermutation has no ternaries. All 720 placements check
  by binary closure. Each of the 24 permutations of four letters is
  required at one of 30 starts in a 33-position word. The missing
  ingredient is coverage across overlapping windows. A search on
  state bits alone would discard which patterns have already occurred.

## Binary Cube proofs

[Binary receipts](binary-proofs.json) · [Reference text traces](../atlas23/proofs.json)

| Case | Text bytes | Binary bytes | Reduction | Index | Emit | Decode | Check |
|---|---:|---:|---:|---:|---:|---:|---:|
| 047c92e7 | 446,901,849 | 203,033,883 | 54.6% | 0.45 s | 1.71 s | 1.60 s | 4.77 s |
| 446faa67 | 2,350,310,530 | 1,138,022,774 | 51.6% | 0.45 s | 10.15 s | 8.23 s | 23.92 s |

The optional [emitter](../atlas23/proof.hpp) writes signed varints and
on Linux flushes each completed 64 MiB block of regular-file output
before advising DONTNEED. The driver decodes to a temporary text file,
so reserve room for both formats. The decoded hashes exactly match the
previous text proofs. Both verified and both wrong-hint controls failed.
This saves storage and adds decoding time. Text remains the default
for the frontend and the standalone driver.

## Reproduction

Use an isolated working copy and one decompressed DIMACS file per
`cases/<gbd>.cnf`. The two locks are [0.8](../atlas08/inputs1.json)
and [2.0](../atlas20/panel/inputs.json). The five census inputs are
selected in `census.py`, and the optional proof replay needs the two
Cube cases from 2.0. Build b0efd64's standalone frontend in a separate
checkout with the same compiler and copy it to `./prior`. The benchmark
scripts create output files in the working directory. Use an available
CPU and at least 4 GB of free disk for the optimized binary replay.

```sh
python3 -B -m np.native_sat.build --dependencies-only --fetch
python3 -B -m np.native_sat.build --frontend-only
gcc -O2 np/tmp/native-sat-v1/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c -o lrat-check
g++ -std=c++17 -O3 np/benchmarks/atlas23/emit.cpp -o emit
python3 -B -m np.benchmarks.atlas24.measure --fixtures
ulimit -v 1953125
taskset -c 36 python3 -B -m np.benchmarks.atlas24.census
taskset -c 36 python3 -B -m np.benchmarks.atlas24.measure
taskset -c 36 python3 -B -m np.benchmarks.atlas23.certify --panel --binary np/tmp/native-sat-v1/atlas-decode
```

The lightweight receipt tests use `python -B -m unittest np.benchmarks.atlas24.test_evidence`.
For native tests build the standard local checkers, then run
`python -B -m unittest np.tests.test_native_planning`. In `np/formal`
run `lake build NPFormal.TransitionSearch`.
