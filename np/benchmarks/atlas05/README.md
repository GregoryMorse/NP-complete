# Atlas 0.5 on retired Main 2025 cases

**Three cases that timed out on every engine in [the 0.4 study](../atlas04/RESULTS.md)
now have checked answers.** All three were chosen after inspecting the
earlier results. The original 60-family score remains 18/60. Adding these
three to that number would mix different binaries and selection rules.

## What the frontend solved

Times are in milliseconds. The standalone columns are medians of three
processes per input with a five-second limit. Each includes program
startup and output. Checking is timed separately. The integrated column
is one run of the ordinary Atlas solver with the same limit and seed.

| Retired input | Method | Certificate | Standalone | Check | Integrated |
| --- | --- | --- | ---: | ---: | ---: |
| random-graph-xorsat | Disjoint Boolean coordinates | [SAT model](certificates/random-graph-xorsat.model.xz) | 3.31 | 2.73 | 7.71 |
| ordering-principle-xor | Recover and eliminate predecessor rows | [16,732 LRAT additions](certificates/ordering-principle-xor.lrat.xz) | 82.79 | 239.75 | 364.31 |
| mutilated-chessboard | Sparse Hall elimination | [69,054 LRAT additions](certificates/mutilated-chessboard.lrat.xz) | 56.87 | 62.86 | 64.00 |
| pigeon-hole | Existing Hall proof | [7,500 LRAT additions](certificates/pigeon-hole.lrat.xz) | 10.67 | 14.93 | 15.71 |
| fpga-routing | Existing Hall proof | [2,092 LRAT additions](certificates/fpga-routing.lrat.xz) | 3.63 | 6.35 | 7.53 |
| minimal-disagreement-parity | Existing affine sampler | [SAT model](certificates/minimal-disagreement-parity.model.xz) | 10.85 | 8.27 | 31.83 |

Both configurations generated the same four proof hashes. The integrated
solver can start with CDCL and discard the preliminary trace on a
structural refutation. The standalone solver has no CDCL dependency.

We also tried the frontend with a **100 ms** limit and a five-second
shared solver budget once per case with each fallback configured. All
12 final attempts completed before either backend started. These cases
measure early exits. They do not measure fallback performance across a
mixed workload. The [first revision](https://github.com/GregoryMorse/NP-complete/tree/30ee9c00cf09098a1f0a3169002089c57a24d382/np/native_sat)
needed about 214 ms on ordering. Both 100 ms attempts on that case
exhausted their five-second budgets after falling back. Its
[original records](initial.json) remain separate. The final frontend
recognizes consecutive groups in flat storage, uses a more compact
representation of the recovered clauses, and waits for process exit
with a watchdog instead of coarse polling. An unordered collector remains
available for shuffled clauses. File order, load and process startup can
change whether a case fits. The slower GI and large Tseitin proofs are
outside the intended short budget.

[Final frontend trials](certificates/targeted.json) · [Integrated records](integrated.json) ·
[Driver](../../native_sat/route.py) · [Structural proof details](../../native_sat/PROOFS.md#table-and-incidence-proofs)

## Separating the pause from inference

The old [raw records](../atlas04/fresh.json) show CDCL, a warmup of 256
and no phase hints on the four completed Atlas runs below. The old
timeout on maximum constraint partition has no such counters.
We replayed all five swings using the [first 0.5 binary](diagnostic.json),
seed zero, one CPU per case, shuffled mode order and a 105-second limit
so slower searches could finish. All twenty models checked.

| Input | Plain conflicts | Eager scan conflicts | Pause-only conflicts | Default conflicts | Plain s | Pause-only s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| unknown-cases | 2,701,128 | 2,701,128 | 378,315 | 378,315 | 104.44 | 12.26 |
| random-csp | 1,953,134 | 1,953,134 | 986,450 | 986,450 | 103.87 | 49.55 |
| maximum-constraint-partition | 440,518 | 440,518 | 588,541 | 588,541 | 34.20 | 57.05 |
| erdos-discrepancy | 86,022 | 86,022 | 159,547 | 159,547 | 31.95 | 60.47 |
| purdom-instances | 177,590 | 177,590 | 31,854 | 31,854 | 16.04 | 2.78 |

Plain uses uninterrupted search. Eager scans at conflict zero and then
runs uninterrupted. Pause-only calls solve with a 256-conflict limit,
skips all structural work and resumes. Default performs its regular
scan at that boundary. Actual checkpoints lie at 256–258 conflicts.

For every row **decision counts also agree within each of the two
pairs**. This strongly supports interruption and resumption as the
explanation for the two extra CDCL completions and the slowdowns.
Counts alone do not prove every branch was identical. The partition
case finished within 60 seconds on the rerun, so we reproduced the
search penalty but cannot establish the exact cause of the old timeout.
The three earlier structural completions are unaffected by this distinction.

## Counting the original witnesses

The SAT benchmark [description by Haanpää, Järvisalo, Kaski and
Niemelä](https://www.cs.helsinki.fi/u/mjarvisa/papers/hjkn.sat05benchmarks.pdf)
explains the AND substitutions used to disguise a linear system.
The detector gets the DIMACS alone. It recovered 148 one-bit blocks and
102 two-bit blocks, with 250 equations of rank 250. Neither this case
nor the ordering case contains a complete direct XOR table.

The Python [count checker](count.py) independently starts at the saved
model. It tests each block with the other bits fixed at that model and
checks the resulting XOR decomposition on **all** assignments of each
local table. It also checks that a block has the same centered truth
function in every incident table. Rank 250 fixes the centered vector
to zero. Every original assignment with these block values satisfies
the input, and every satisfying assignment has these values. The blocks
are disjoint and cover all 352 variables. Therefore the [exact model
count](count.json) is

**1¹⁹⁰ × 3⁶⁰ = 42,391,158,275,216,203,514,294,433,201.**

A general substitution can have unequal preimage sizes. The product
above applies because the compressed vector is unique. The checker
declines rank-deficient cases. [BlockMultiplicity.lean](../../formal/NPFormal/BlockMultiplicity.lean)
proves the product rule given injectivity and the centered acceptance
equivalence. The instance extraction, rank computation, and LRAT replay
remain computational checks outside that theorem.

## Evidence and reproduction

All inputs are drawn from the [published lock](../atlas04/inputs.json).
These are selected regressions on an AMD EPYC 7513 host, GCC 11.5.0,
Python 3.12 and Linux user systemd scopes. Each worker had a
1,800,000,000-byte memory cap and no swap. Five low-priority workers
handled the control study. The final structural trials ran sequentially.
The two backend configurations use the same standalone executable.
All UNSAT traces were verified by the pinned `lrat-check` against the
original DIMACS, and every model was evaluated clause by clause.

The first command below only checks archived evidence. Replaying all six
certificates needs the verifier binary and the eleven locked files used
by this study. Run from the repository root.

```sh
python -B -m np.benchmarks.atlas05.check
python -B -m np.native_sat.build --fetch
python -B -m np.native_sat.build --frontend-only
python -B -m np.benchmarks.atlas05.diagnostic --fetch
python -B -m np.benchmarks.atlas05.check --replay
python -B -m unittest np.tests.test_native_frontend np.benchmarks.atlas05.test_evidence
(cd np/formal && lake build NPFormal.BlockMultiplicity)
```

For a separate Linux replication first build the two pinned Kissat
variants with `python3 -B -m np.benchmarks.blind25.build --fetch`.
The original control study used commit `30ee9c0`. Use a new worktree to
preserve existing results. The targeted runner creates
`np/tmp/blind25/final05` and requires it to be absent on entry.

```sh
python3 -B -m np.benchmarks.atlas05.diagnostic > np/tmp/controls05.json
systemd-run --user --scope -p MemoryMax=1800000000 -p MemorySwapMax=0 -- nice -n 15 python3 -B -m np.benchmarks.atlas05.targeted
systemd-run --user --scope -p MemoryMax=1800000000 -p MemorySwapMax=0 -- nice -n 15 python3 -B -m np.benchmarks.atlas05.integrated > np/tmp/integrated05.json
```

The next broader experiment should compare a fixed frontend budget
against both unmodified engines on a preregistered mixed panel. Include
the pause-only control. General certified symmetry breaking, SBVA and
faster DRAT replay remain open. No new blind panel was opened here.
