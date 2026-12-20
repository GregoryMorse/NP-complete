# Atlas 2.7 | A transport refutation and two verification controls

**One additional checked UNSAT result** on the retired
[2.5 panel](../atlas26/RESULTS.md). The standard frontend now refutes
the 33-step sliding puzzle `ceed053b` in a median **0.580 s**. Neither
verification control gained a solve. Their wire projections remain
offline. We chose all three inputs after the [2.6 diagnostics](../atlas27/README.md).
The previous held-out scores stand unchanged.

## RR172. Turning additive distances into a Hall proof

The puzzle has 25,300 variables, 94,772 clauses and 17 possible goal
times. [Atlas 2.6](../atlas27/bound.py) found a 35-move lower bound.
This release derives the contradiction in ordinary LRAT starting from
the original DIMACS clauses. The checker receives no distance tables,
search transcript or external puzzle assumptions.

| Measurement | Result |
|---|---:|
| Verified runs, frontend only | 3/3 |
| Median solve including proof output | 0.580 s |
| Median independent lrat-check | 1.031 s |
| Text LRAT | 86,438,695 bytes |
| Total additions | 598,052 |
| RUP / non-vacuous RAT / pure pivot | 478,052 / 79,013 / 40,987 |
| Strict Python replay | 6.137 s |
| Disable planning | UNKNOWN |

[Trials, hashes and corruption tests](puzzle.json) ·
[Controller replay](puzzle.py) · [Strict checker](../atlas25/strict.py)

The runs used the usual 100 ms discovery window. After verifying the
chain, the frontend now prints `c transport-ready` before attempting
the distance search. All three runs used the existing 3 s completion
budget and emitted byte-identical proofs. A direct run outside the
controller peaked at 142,728 KiB RSS. Both checkers rejected an invalid
final premise. Disabling planning produced no proof.

### Why 34 payments are enough

Think of the numbered pieces as tokens. Each move charges one departure
position. Only one token can occupy that position. For a token with
initial potential at least d, count its charges up to each time. If its
current potential is D, then it must already have received at least
d − D charges. At the goal D is zero. This statement remains useful
even if several different times are allowed for the goal.

[The compiler](../../native_sat/transport_proof.hpp) uses this observation
as follows.

1. Recover the selector split for every frame and derive the signed
   copies and movement guards from input clause IDs. Check the initial
   unit and **every** disjunct of a goal clause. All must pin the same
   target at a known time.
2. Truncate the quotas to a total of 34. There is no need to prove the
   35th charge to contradict a horizon of 33. Define a per-token payment
   as a disjunction over the four actions, each requiring the selector
   and label bits at the charged position.
3. For each token, use prefix thresholds and a fresh event for the first
   attainment of each threshold. For example, the third event needs a
   current payment, two previous payments and fewer than three previous
   payments. The corresponding threshold is the previous threshold or
   the new event.
4. Derive each positive lower bound conditional on the raw control bits
   and token label. For each possible action, propagate the copies
   backwards to the predecessor. Use a previous threshold or a paid
   increment, then resolve the four action cases. Each implication
   must pass local ordered unit replay. The computed distances only
   select which clauses to try.
5. Every goal alternative implies the required thresholds by the last
   frame. Each rank therefore occurs at some step. Distinct ranks of
   one token cannot first occur together. Different tokens require
   incompatible labels under the same action, and selectors for
   different actions exclude one another.
6. Pass the resulting 34 demands, 33 columns and checked column
   exclusions to [the existing dense Hall compiler](../../native_sat/dense_hall.cpp).
   The prefix has 468,483 additions. RR145 contributes exactly
   (11 × 33³ − 6 × 33² − 2 × 33) / 3 = 129,569 more.

The total of 35 remains a semantic lower bound. This LRAT file proves
the requested 33-step instance UNSAT. It does not certify the minimum
for variants with additional moves.

[TransportHall.lean](../../formal/NPFormal/TransportHall.lean) proves
the progress invariant, first attainment of every required rank,
exclusivity across tokens and the reduction to
[HallPrefix.rectangle](../../formal/NPFormal/HallPrefix.lean), assuming
the stated local inequalities, quotas and single-payment property.
It checks the Hall cost at 33. The C++ extractor and proof writer
remain outside that formalization. LRAT checks their concrete output.

### Limits and negative controls

The new route applies after the stationary four-action recognizer, with a
gap over 28, a single initial unit, and a disjunctive goal covering the
final frame. The certificate path caps the horizon at 40 and limits
the product of control states, positions, selected tokens and frames
to 1,400,000. It buffers fewer than 900,000 prefix additions and fewer
than 24 million literal and hint entries. Unverified proposals are
discarded before I/O. Search failure by itself cannot produce UNSAT.

[Shuffled 4 × 4 tests](../../tests/test_native_transport_hall.py) exercise
a separate 29-step construction with 30 demands, a free alternative
invalidating the goal cover, and a disabled-pass control. Both negative
tests require an empty proof file.

## Verification experiment | Projecting equivalent wires

[Measurements and artifact digests](verification.json) ·
[Producer](functional.cpp) · [Independent replay](replay.cpp) ·
[Import measurement](load.cpp)

The [earlier census](../atlas27/README.md) measured possible definitions.
The question here was whether substituting provably equivalent outputs
actually relieved the linked-list safety memory failure or helped the
hardware model checker.

| Linked-list swap safety, 02f6ca52 | Original | Units + deduplication | Also merge wires |
|---|---:|---:|---:|
| Clauses | 33,181,429 | 31,700,297 | 27,439,475 |
| Constants | — | 469,186 | 469,186 |
| AND / mux identities | — | 0 / 0 | 273,388 / 704 |
| LRAT prefix additions | — | 469,186 | 1,020,186 |
| Preparation | — | 10.00 s | 14.76 s |
| Independent projection check | — | 17.63 s | 11.28 s |
| CaDiCaL import, peak RSS (KiB) | 4,231,144 | 3,895,396 | 3,464,704 |
| CaDiCaL import time | 11.93 s | 11.67 s | 10.02 s |
| Separate 4 GB solve | OOM | OOM | OOM |

The merged formula reduces import RSS by 18.1% against raw and 11.1%
against the units control. Projecting the formula took longer than the
import time saved. The import-only measurement uses the same pinned
CaDiCaL with LRAT tracing to a null sink and a higher memory allowance.
Its RSS excludes subsequent solving and differs from the cgroup's
aggregate charge. The 4 GB cap applies to each solver invocation, with
zero swap and a 60 s timeout. **All three hit the cap.** These single
diagnostic runs do not establish an end-to-end speedup.

| Hardware model checking, 889b6d29 | Units + deduplication | Also merge wires |
|---|---:|---:|
| Clauses | 372,379 | 372,313 |
| AND / mux identities | 0 / 0 | 6 / 12 |
| LRAT prefix additions | 28 | 112 |
| Preparation | 0.06 s | 0.16 s |
| Independent projection check | 0.06 s | 0.05 s |
| CaDiCaL at 60 s | timeout | timeout |

The earlier 8,521 mux candidates were recognizable structures. Only
12 wire substitutions followed from this test. Similarly, shared
AND/XOR input pairs in the census do not establish half-adder semantics.
The raw 889b6d29 timeout is in the older 2.5 panel.

### What the wire check establishes

The offline tool derives units with explicit reasons. For identical
signed AND inputs, the forward binaries of one output and the defining
clause of the other prove each implication. For muxes, both selector
branches must establish the same signed output relation. Each identity
requires two implications. A mux additionally uses four branch clauses.
This gives 469,186 + 2 × 273,388 + 6 × 704 = 1,020,186 additions.

A second executable checks every RUP hint against the input or an earlier
line, then checks every map entry against those proven units and pairs.
Representatives must be flat. The checker substitutes the map into every
original clause and compares the simplified clause set in both directions
using exact literal equality. Tautologies and duplicate clauses can
disappear. Wire numbers are preserved. For a projected SAT answer the
discarded wires would have to be reconstructed before model checking.
Free assignments to unused DIMACS variables are not distinct projected
models.

These artifacts certify the wire identities and the projection. They
are proof prefixes only. No complete verification refutation or model
result is claimed. No backend proof concatenation is enabled. Neither
rewrite is in the production controller.

[Small controls](controls.py) compare exhaustive assignments on retained
variables across 32 shuffled cases and reject corruption of the map,
CNF and prefix. An initial detector missed one orientation of an
inverted mux. The table uses the corrected pass. When the correction
left an input byte-identical, the paired backend observation was reused
only after a digest check. The changed projections were rerun.

## Reproduction

Use a disposable Linux checkout with Python 3.11+, GCC, GNU time and a
user systemd manager with memory accounting. The server used GCC 11.5,
Python 3.12.7 and the pinned CaDiCaL 3.1.0 and lrat-check sources.
The [script](run.sh) restores only these three published CNFs, checks
both compressed and raw hashes against the [previous manifest](../atlas26/inputs.json)
and writes artifacts in the checkout root. Allow several GB of temporary
storage. The verification replay is separate from the competition
controller. Its summary expects the observed failures and stops for
independent validation if a backend produces an answer.

```sh
python3 -B -m np.native_sat.build --dependencies-only --fetch
python3 -B -m np.native_sat.build --frontend-only
bash np/benchmarks/atlas28/run.sh
python3 -B -m unittest np.tests.test_native_transport_hall np.benchmarks.atlas28.test_evidence
(cd np/formal && lake build NPFormal.TransportHall)
```

With only the hash-locked puzzle at `./ceed053b.cnf` and the built
frontend and checker, run `python3 -B -m np.benchmarks.atlas28.puzzle`
for both replays. Use the command below to keep a copy of the certificate.

```sh
python3 -B -m np.native_sat.route ceed053b.cnf --backend none --proof-prefix ceed053b
```
