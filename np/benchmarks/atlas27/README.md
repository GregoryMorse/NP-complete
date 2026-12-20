# Atlas 2.6 | Two new SAT models on retired benchmarks

**Follow-up.** [Atlas 2.7](../atlas28/README.md) subsequently closed
the 33-step case with LRAT. The measurements below describe 2.6.

The 2.5 panel's five improvements over 2.0 with CaDiCaL were all UNSAT.
This follow-up recovers complete models on two of its SAT misses.
It also identifies a 35-move lower bound on a 33-step problem.
Atlas returns **UNKNOWN** on that one. The bound has a separate semantic
check and no LRAT proof.

This is a development study on [ten selected misses](../atlas26/inputs.json)
and [one older positive control](../atlas08/inputs1.json). We inspected
these inputs before implementing the methods. The [frozen 2.5 score](../atlas26/RESULTS.md)
stands unchanged. No fresh panel, CDCL rerun or comparison of competition
rankings is implied.

## Frontend replay

| GBD prefix | Case | Frozen 2.5 | 2.6 | Independent model check | Search evidence |
|---|---|---:|---:|---:|---|
| 3dbec93f | Sliding puzzle, 36 steps | miss | SAT 35.075 ms | 82.641 ms | bound 36, 189 DFS visits |
| ceed053b | Sliding puzzle, 33 steps | miss | miss 80.353 ms | — | bound 35, root pruned |
| 97f2d368 | Partial permutation cover | miss | SAT 9.495 ms | 13.692 ms | 15 patterns at 17 starts |
| 53d23b2b | Sliding puzzle, 32 steps, control | SAT 1,972.550 ms | SAT 31.128 ms | 74.019 ms | bound 32, 177 DFS visits |

[Raw records and packed models](results.json) include executable and input
hashes. Each new model disappeared on a replay disabling the corresponding
family (`--no-planning` or `--no-packing`). Both versions found valid,
different assignments on the 32-step control. The time ratio of about 63
on that one input is descriptive. All seven other inputs remained misses.

[Measurement](measure.py) ran standalone Linux frontends on one server,
GCC 11.5, seed 0, LRAT mode, 15 s timeout per invocation. We timed one
frozen 2.5 invocation, three current invocations per row above (medians
shown), and one per binary on each other case. Wall time includes process
startup and native model validation. The separate Python check streams
the original CNF. Positive variable i is bit i−1 of the hexadecimal
`bits` integer, with all other variables false. All three current models
were stable across repeats and passed a second replay from the archive.

## RR170. Additive distances for guarded permutations

[The wire probe](wires.cpp) found the same 130-bit transport at 32, 33
and 36 steps. Four choices each copy all 130 bits under one guard.
The old meet search allowed two radius-14 balls and at most four bridge
moves. Increasing the bridge alone would grow the search rapidly.

[The new search](../../native_sat/transport_cost.hpp) splits the wire
permutation orbits into guard controls and synchronized data lanes.
It aligns lanes by propagating a proposed image through all four actions.
At each position the tuple of lane bits gives a label. Start and goal
must contain the same distinct labels. Here 10 control bits leave 24
positions with five bits each. The reachable control automaton has
25 states and 80 transitions. No grid geometry or tile identities are
supplied to the search.

Choose one departure position per action. Charge the move to the token
at that position. For each token, project onto its position and the
control state. A projected edge costs one when it uses that position
and zero otherwise. For any transition from s to t, each token potential
satisfies

```text
D_i(s) <= D_i(t) + charge_i(s,t)
sum_i charge_i(s,t) <= 1
```

The second inequality follows from distinct occupancy, even if a move
transports many tokens. The sum of the initial potentials lower-bounds
the number of steps to a zero-potential goal.

The C++ search tries charge positions for two inverse pairs. It contracts
zero-cost arcs, requires distinct positions at each control to remain
separate and uses reverse BFS. It attempts depth-first search when a gap
exceeds 28, retaining the old meet fallback through 32. The recognizer
requires four stationary unsigned permutations and single guards. It
allows at most 192 wires, 20 control bits, 64 reachable control states,
16 parallel lanes, 3–32 positions and 64 frames. Search stops at 500,000
visits. Avoiding immediate inverse moves away from the goal may miss
a required history. Only a full model passing every original clause
can produce a SAT exit. Neither search exhaustion nor the reported bound
authorizes UNSAT.

### Scope of the lower-bound evidence

[An independent Python reader](bound.py) checks this particular encoding
directly against the CNF. Each assignment to a selector pair implies
one of the four actions, with a forced guard and a signed clause pair
for every copy. The initial unit fixes the start. Every disjunct of a
required goal clause forces the same target at one identified time.
The reader checks the bit layout, preservation of labels and the
permutation at every frame. It uses its own charge proposal (positions
19, 4, 3, 0 in sorted action order) and reverse 0–1 BFS **without**
contraction. It checks every local inequality on each projected graph.
Deleting one necessary copy clause broke the check on both new puzzles.

The 36-step and 32-step assignments attain the lower bounds, excluding
all earlier goal times. On ceed053b all 17 permitted goal times are odd,
from 1 through 33, below 35. That rules out a model under the checked
transition premises. [Lean](../../formal/NPFormal/TransportCost.lean)
proves the charge and path inequalities, checks sums 35 and 36 and
derives the conditional 33-step impossibility. CNF extraction and the
computed potential tables remain outside the Lean proof. Compiling these
premises and the bound into LRAT is the missing step for solver credit.

## RR171. Optional windows under a distinct-pattern constraint

On 97f2d368 there are 5,569 variables, 35 units, 17,803 binary clauses
and 2,675 ternaries. No long positive placement row exists. A higher
width cap on the previous packing scan would have no effect.

[The SAT path](../../native_sat/packing.cpp) screens binary-heavy formulas
with units and width at most three. It follows candidate OR leaves with
short binary fanout, permitting one alias. Projected implications recover
the coordinates each placement fixes. Placements fixing the same set of
coordinates form a window. In sorted coordinate order the heuristic tries
a previously unused sign pattern consistent with earlier decisions,
propagating the full binary closure after each pick. It can skip windows.
It uses bounded propagation on the original formula to fill the remaining
variables, then validates every original clause. Variable numbering can
affect the order and success of the heuristic.

Here there are 17 windows with 20 unary coordinates each and 120 possible
permutations per window. Decoding the first 84 bits in four-bit groups
gives **123451234152341253412**. Its length-five windows contain 15
distinct permutations of five symbols. This instance asks for partial
coverage. It does not require all 120 permutations in the word.

## Five verification misses

[The offline gate census](gates.cpp) propagates units to a fixed point,
then indexes surviving clauses. It ran separately from the solver,
including on the 33,181,429-clause input that the frontend screens out.
The large scan used a 10 GB memory budget. Production size gates are
unchanged.

| GBD prefix | Status | Active variables | Signed ANDs | Unique drivers | DAG outputs | Depth | Repeated inputs | Mux candidates | XOR2 | XOR2 sharing an AND pair |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| a552a058 | UNSAT | 46,073 | 35,939 | 32,513 | 7,489 | 14 | 2,204 | 0 | 1,254 | 535 |
| 6a3e3d3a | UNSAT | 43,859 | 18,282 | 18,205 | 18,119 | 15 | 0 | 2,247 | 604 | 34 |
| 889b6d29 | SAT | 91,312 | 33,386 | 32,033 | 27,981 | 32 | 6 | 8,521 | 1,699 | 0 |
| 02f6ca52 | UNSAT | 2,194,327 | 858,030 | 856,374 | 846,783 | 203 | 273,388 | 105,684 | 405,718 | 151,494 |
| 5ff92b9f | SAT | 20,127 | 1,732 | 1,732 | 1,732 | 31 | 0 | 0 | 12,098 | 651 |

Status comes from the input manifest. The census gives syntactic evidence
for follow-up tests. It cannot determine the original circuit uniquely.

* Each signed AND requires a clause of width 3–32 and all its reverse
  binaries. Repeats count definitions beyond the first on the same
  signed input list. Duplicate gate records are removed.
* The AND dependency graph treats ambiguous or absent drivers as sources.
  DAG outputs count uniquely driven variables reached by topological
  sorting. Cycles and their blocked descendants are omitted from depth.
* Mux candidates require paired conditional wire relations under both
  polarities of one selector and distinct data inputs. Complete parity
  tables require distinct sign masks. No direct four-variable parity
  table was detected. A shared pair alone cannot establish an adder.
* The [census controls](audit.py) cover signed gates, unit chains, shared
  inputs, muxes with a missing clause and parity tables with a duplicate
  clause in place of a required sign.

The clearest next verification experiment is a bounded pass merging
identical signed gate inputs on 02f6ca52. Measure actual memory savings
and certified equivalences against the backend's own simplification.
The smaller 889b6d29 suggests a separate mux experiment. An assumption
that all five inputs need the same arithmetic rule lacks support here.

## Exactly-one local search

The [offline prototype](domains.cpp) required disjoint positive rows with
direct pair exclusions covering every variable. It kept pinned choices,
scored violated pairs and uncovered positive demands, sampled up to five
affected domains per step and used tabu tenure with occasional random
moves. [Five seeds](search.json) per case, 200,000 steps each, produced
the following best violation counts in seed order.

| Input | Domains | Variables | Best counts, seeds 0–4 |
|---|---:|---:|---|
| coloring eb8a25e0 | 421 | 5,894 | 6, 9, 8, 6, 6 |
| random-csp bd3f31c8 | 59 | 1,534 | 2, 3, 3, 3, 2 |

Both cases have complete domain coverage. None of the ten runs solved
its case. This prototype remains outside the default frontend.

## Reproduction

Run from the repository root in a disposable Linux checkout. Use Python
3.11 or newer. [Input restoration](inputs.py) checks the original and
compressed hashes, variable counts and clause counts. It creates symlinks
under `cases/`. To replay the archived models and projections, no old
solver binary is required.

```sh
python3 -B -m np.benchmarks.atlas27.inputs
python3 -B -m np.benchmarks.atlas27.audit --replay
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic np/benchmarks/atlas27/gates.cpp -o gates
python3 -B -m np.benchmarks.atlas27.audit --circuits
python3 -B -m unittest np.benchmarks.atlas27.test_evidence
(cd np/formal && lake build NPFormal.TransportCost)
```

For timings, put the original frozen Linux frontend at `./old-front`.
The measurement driver requires the exact digest in
[the 2.5 archive](../atlas25/results.json). The baseline source is in
commit `2dcd1a6347c8046e0ea34d4201ef8a6e1d5aa837`. Build it separately
with the same compiler and frontend-only command. A different toolchain
may produce a different binary. The offline census needs more memory
than a normal frontend run.

```sh
python3 -B -m np.native_sat.build --frontend-only
python3 -B -m np.benchmarks.atlas27.measure > measured.json
g++ -O3 -std=c++17 np/benchmarks/atlas27/domains.cpp -o domains
python3 -B -m np.benchmarks.atlas27.local_search > measured-search.json
g++ -O2 -std=c++17 np/benchmarks/atlas27/wires.cpp np/native_sat/dense_hall.cpp -o wires
./wires cases/3dbec93f.cnf
```
