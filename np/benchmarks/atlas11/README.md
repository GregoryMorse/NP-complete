# Atlas 1.1

## Held-out evaluation

The [360-trial comparison](RESULTS.md) covers 60 new Main 2026 inputs
across 27 familiar family labels. **With CaDiCaL fixed, 1.1 verified 19
versus 15 for 1.0, with four wins and no losses.** Both solved the same
10 SAT cases. UNSAT rose from 5 to 9 of 30. The sum of PAR-2 scores fell
by 479.19 s. One seed per input limits conclusions about timing variation.

All four [new refutations](RESULTS.md#new-clique-hall-refutations)
used clique-Hall before starting the backend. Three were colouring cases
and one was channel routing. Each timed out in all three stock engines
and 1.0. Together the four took 157 ms to solve and 238 ms to check on
the 1.1 + CaDiCaL runs. Both 1.1 configurations produced identical proof
hashes for each case. [Independent regeneration](confirm.py) recovered
the same hashes, counted every line and passed `lrat-check` again.
The [four cores](confirmed.json) had 12, 15, 24 and 30 slots.
[Dense recognition](../../native_sat/dense_hall.cpp) already caps k at 80,
or 1,864,480 additions. The data do not test the upper end of that cap.

With AE-Kissat-MAB on untouched inputs, 1.1 led this panel at 21/60,
ten wins and zero losses against stock AE. Relative to 1.1 + CaDiCaL,
the three wins and one loss all used fallback search. Total checking
took 200.47 s with AE versus 35.38 s with CaDiCaL. The run did not
include a 1.0 + AE configuration. The three CaDiCaL-based configurations
hit the memory limit on the same miter input, `e85fb114`.

The only applied symmetry rewrite used the existing block detector
on exam scheduling, `c44762c4`. Both versions solved it. The new
individualization search, colour projection and explicit capacities
contributed no additional verified answers on this panel. All six
configurations missed 36 cases, 19 UNSAT and 17 SAT. The comparison
does not establish which of overlapping symmetry or more general
cardinality reasoning would recover more of those cases.

## Retired cases

The [previous comparison](../atlas10/RESULTS.md) left 49 cases without
a verified answer from any configuration. A shared miss can include
a checker timeout. We used these inputs for development. The six cases
below were targeted standalone checks of the final frontend on Linux,
with a 1.8 GB job cap and an independent checker. The recorded solve
times include process launch and writing the proof. They exclude replay.
They are single observations, with a ten-second diagnostic timeout.

| Family | GBD prefix | Result | Solve | Proof bytes |
|---|---|---|---:|---:|
| Channel routing | `2027301e` | 51 rows, 50 slots, LRAT | 61.77 ms | 22,482,640 |
| Channel routing | `bcdc8948` | 21 rows, 20 slots, LRAT | 28.44 ms | 1,320,225 |
| Graph coloring | `6ddda968` | 31 rows, 30 slots, LRAT | 99.74 ms | 4,806,895 |
| Exam scheduling | `92b22042` | 71 rows, 70 slots, LRAT | 224.77 ms | 67,149,776 |
| Clique coloring | `5d06225b` | 7 positions projected onto 6 colours, LRAT | 110.85 ms | 5,166,387 |
| Random graph XORSAT | `75429ff7` | Model checked against the original CNF | 4.98 ms | — |

A [separate pass](retired11.json) under the controller's usual frontend
limits reproduced all six verified answers among the 49 misses. It
returned unknown 42 times and reached one timeout. The largest proof,
for exam scheduling, took 0.865 s to check on that pass.

The 30-colour graph contains a clique of at least 54 vertices.
The certificate uses only 31. The 70-slot exam case contains 90
mutually adjacent rows. Both channel cases have enough explicit
binary exclusions for plain Hall deficits. No higher capacities were
needed there. The separate explicit-capacity compiler has small signed
tests at capacities 1, 2 and 3. The cardinality benchmark with 851
variables uses a mixture of binary, ternary and four-literal clauses.
We have no verified solve for that case from this work.

The XORSAT input has exactly 250 distinct supports of width three,
four clauses per support, and 250 Boolean variables. The old table scan
starts at width four. The old shortened-table solver required both
binary evidence and at least one incomplete table. The pure path now
solves complete ternary systems directly with free coordinates set to
zero. Every candidate must pass the original CNF checker.

## Local symmetry and gate diagnostics

The 1.0 [discovery baseline](before.json) and the [final 1.1 census](after.json)
each found 23 eligible cases among 49 misses and produced the same
single plan on clique coloring. Local refinement visited search nodes
on 16 of those inputs without producing another plan. The final version retains the existing
three-block requirement. The [local search](../../native_sat/rewrite/README.md#atlas-11-local-refinement)
passed controls on a signed edge action, a colour class larger than
128 and a swap moving more than 512 variables. It does not implement a
full overlapping-action sorting compiler.

All three retired XOR-shifting cases have 32 unit clauses and the
following structure under the DIMACS topological
ordering. For each XOR table take the largest variable as output.
For each remaining ternary, require the two supporting binaries.
Check that outputs are unique and inputs precede their gate.

| Prefix | Variables | Complete XOR tables | Binary-backed gates | Inputs | Largest direct fanout into binary-backed gates |
|---|---:|---:|---:|---:|---:|
| `ad5b80bb` | 1,866 | 1,456 | 378 | 32 | 2 |
| `d10b8bcd` | 2,965 | 1,673 | 1,260 | 32 | 2 |
| `a110c131` | 2,872 | 1,580 | 1,260 | 32 | 2 |

This rules out a single high-fanout switch in these encodings.
It does not rule out a small indirect cutset or prove a lower bound
on mixed search. No change to mixed branching was made on that basis.

## Reproduction

The controller is built with the same dependencies as [1.0](../atlas10/README.md#reproduction).
From the repository root, build and run the local checks with

```sh
python -m np.native_sat.build --frontend-only
python -m np.native_sat.build --fetch --dependencies-only
python -m np.native_sat.rewrite.build
python -m np.benchmarks.blind25.build --fetch
python -m unittest np.tests.test_native_hall11
python -m np.native_sat.rewrite.run input.cnf --mode auto --backend cadical --proof out.lrat
```

Use `--backend ae` for AE-Kissat-MAB on untouched inputs. The
[diagnostic script](diagnose.py) uses the normal controller frontend
caps for a separate screen of the 49 misses and performs independent
checking. It also examines the older XOR-shifting case. To reproduce
the standalone table use `atlas-front --lrat INPUT.cnf NEW.lrat` on
the indicated inputs, with an original-CNF model check or `lrat-check`.

The [proof notes](../../native_sat/PROOFS.md#atlas-11-certified-hall-reductions)
explain the dense prefix construction, lifted choices and cost bounds.
From `np/formal`, run `lake build NPFormal.HallPrefix`. Lean checks
mathematical implications and counts. Testing and certificate replay
cover the executable implementation.

## Frozen evaluation protocol

[Metadata selection](panel.py) excludes every GBD and isomorphism hash
from Main 2025 and the earlier 44- and 80-input Main 2026 evaluations,
plus the listed exclusions. It selects 30 SAT and 30 UNSAT cases with
a deterministic hash ordering, at most three per label. All 27 labels
have appeared previously. There are 12 triples, nine pairs and six
singletons. The evaluation concerns unseen instances within familiar
families. It uses known-status inputs and a single solver seed.

Both Linux hosts produced [the same freeze](freeze.json) before the
first new CNF download. It pins the current source files, seven
binaries, the previous release's exact frontend and rewrite binaries
and its Python controller. Input manifests for [shard zero](inputs0.json)
and [shard one](inputs1.json) hash compressed and expanded bytes.
The [runner](run.py) rechecks inputs, confines jobs to distinct physical
cores, caps each solver and checker job at 12 billion bytes with no
swap and limits concurrency to ten on each 251 GiB host. Both hosts
had at least 232 GiB available before the run. The same host runs all
six arms for a case in deterministic shuffled order. Solver time
includes dispatch and proof assembly. Verified answers have 60 s for
solving, with a separate 300 s proof checker deadline. Uncredited
runs cost 120 s. AE arms use the isolated Kissat command adapter.
All completed rewrites route to CaDiCaL with LRAT.

To reproduce the panel, also build the 1.0 frontend and rewrite tool
at commit `c81269d` in a separate checkout. Copy its `atlas-front`,
`atlas-rewrite` and `np/native_sat/rewrite/run.py` into `np/tmp/atlas10/`
in the new checkout. The baseline files must match the 1.0 freeze.
The ordinary Linux worker requirements and build-root normalization
are documented in the [1.0 instructions](../atlas10/README.md#reproduction).
Use `python3 -m np.benchmarks.atlas11.panel lock i` and then
`python3 -m np.benchmarks.atlas11.run i`, replacing i with the shard
number. The two result files go to `np/tmp/blind25/results11-i.json`.
The [completion receipts](receipts.json) pin the archives from these
two jobs, including timestamps. On each host, the optional command
`python3 -m np.benchmarks.atlas11.confirm i` checks the clique-Hall
certificates using the saved job output and cached CNFs. It prints
the proof metadata for that shard. The combined records in
[confirmed.json](confirmed.json) are sorted by slot count.

To reproduce the published tables offline from the archived rows, run
`python -m np.benchmarks.atlas11.report` followed by
`python -m unittest np.benchmarks.atlas11.test_evidence`. The generator
checks the original archive hashes. Keep independent reruns separate.
