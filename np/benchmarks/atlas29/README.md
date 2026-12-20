# Atlas 2.7 on held-out Main Track instances

**The improvement was concentrated in sliding puzzles.** On the primary
sample, Atlas 2.7 and 2.5 with CaDiCaL solved the same 7 of 32 instances.
On the targeted sample, the same comparison went from 5 to 10 of 15.
All six scored puzzles were solved by the 2.7 frontend before CDCL.
The net change on the nine packing formulas was zero.

[Full scores and per-case timings](RESULTS.md) · [Frozen protocol](freeze.json) ·
[Trial receipts](receipts.json) · [Post-score puzzle checks](#three-unscored-puzzle-diagnostics)

| Configuration | Broad /32 | Broad PAR-2 s | Puzzles /6 | Packing /9 | Focus /15 | Focus PAR-2 s |
|---|---:|---:|---:|---:|---:|---:|
| CaDiCaL 3.1.0 | 4 | 3,499.85 | 0 | 2 | 2 | 1,609.61 |
| Kissat 4.0.4 | 7 | 3,123.52 | 0 | 2 | 2 | 1,613.49 |
| AE-Kissat-MAB | 10 | 2,931.96 | 0 | 4 | 4 | 1,414.92 |
| 2.5 + CaDiCaL | 7 | 3,141.15 | 1 | 4 | 5 | 1,284.64 |
| 2.7 + CaDiCaL | 7 | 3,155.39 | 6 | 4 | 10 | 626.70 |
| 2.7 + Kissat | 9 | 2,882.82 | 6 | 4 | 10 | 644.83 |
| 2.7 + AE | **11** | **2,756.92** | 6 | 5 | **11** | **508.39** |

Of 329 scored trials, 46 SAT models and 53 UNSAT proofs checked.
There were 219 solver timeouts, six memory kills and five checker
timeouts. Another 28 trials were diagnostics. These are small,
single-seed, 60-second samples. The results cannot predict competition
rank or a success rate over the full archive. The directory name
`atlas29` indexes this study. The solver under test is **2.7**.

## What changed on the broad sample

The frontend solved exactly the same three cases across both releases.
Colour Hall closed `18c0eb46`, Hall closed register allocation
`7aaf3275`, and graph parity closed `4d2f74ef`. Only the first and
third defeated all three stock engines. The 2.7 gains over stock were
3 wins and 0 losses with CaDiCaL, 2 and 0 with Kissat, and 2 and 1
with AE. A post hoc union of all seven arms covers 14/32.

The increase of 14.24 s in CaDiCaL PAR-2 from 2.5 to 2.7 includes
11.70 s on planning `00aefd1f`. All three CaDiCaL configurations there
gave byte-identical LRAT proofs. Each of the four DRAT runs returned
UNSAT within 45 s but lost credit at the 180 s checking deadline.
The fifth checker timeout was 2.7 + Kissat on software verification
`eb659cd2`. The two memory failures in every CaDiCaL configuration
were software verification `6008b958` and hypertree decomposition
`04157f71`.

For the 29 paired CaDiCaL frontend misses, median screening fell from
36.56 to 33.80 ms. Both releases reached the one-second cap on
`04157f71` and graph isomorphism `0a11a3dc`. A single observation
per release does not establish a speed change. The most useful next
broad test is recovering the missed Tseitin formula `ff5170c6` and
the missed graph-isomorphism structure, with the three working
structural cases retained as controls.

## Where the six focused gains came from

With CaDiCaL, six cases changed from unsolved to verified and one went
the other way. Times below are medians of the three 2.7 frontend runs
with the different fallbacks. Each SAT result includes a total model
checked on the original CNF. Puzzle horizons are recovered from the
goal disjunction. The filename can describe a different number.

| GBD | Family | Latest goal | Additive lower bound | Answer | Solve ms | Check ms |
|---|---|---:|---:|---|---:|---:|
| `889f6aa7` | Partial permutation cover | - | - | SAT | 15.73 | 30.21 |
| `31311e68` | Sliding puzzle | 42 | 42 | SAT | 56.30 | 132.04 |
| `3bdc1cbc` | Sliding puzzle | 39 | 39 | SAT | 54.38 | 123.39 |
| `07c3cce5` | Sliding puzzle | 47 | 45 | SAT | 63.70 | 143.01 |
| `3d8792b5` | Sliding puzzle | 34 | 34 | SAT | 48.48 | 107.70 |
| `6b1d903a` | Sliding puzzle | 35 | 37 | UNSAT | 898.48 | 1,710.58 |

The [untimed replay of 2.6](replay1.json) used its archived executable
hash on all 19 inputs in shard 1. It reproduced the first five models
and returned UNKNOWN on the last row. **One additional structural
answer is attributable to 2.7** on this sample. Its transport proof
assigns 36 mandatory payments to only 35 steps. All three LRAT files
had the same digest and 688,157 additions in 99,930,710 bytes. The
independent strict check counted 546,686 RUP, 92,925 non-vacuous
RAT and 48,546 pure-pivot additions.

The other three structural solves in the focused sample already
worked in 2.5. The 30-step puzzle `6c34b703` dropped from 792 ms
to 43.52 ms median. Packing still proved `b2c92aeb` and constructed
a model on `5ea9d54e`. Six packing inputs reached the backend in
both releases.

Across [broad](replay0.json) and [focused replay](replay1.json),
all five distinct 2.7 structural refutations reproduced their trial
digests and checked again with lrat-check. The second Python checker
verified 881,192 additions in four proofs. It skips deletions, so
the Tseitin proof has only the native check. All regenerated frontend
models also passed an independent clause-by-clause check.

### Both losses remain scored

* On broad set covering `a33d32bb`, AE solved at 59.790 s while
  2.7 + AE missed the cutoff after a 38.8 ms screen. The
  [90 s control](cutoff0.json) finished both in 52.46–52.50 s with
  the same proof digest as stock in the original run.
* On focused packing `5584cc46`, 2.5 + CaDiCaL solved in 58.750 s.
  Both stock and 2.7 + CaDiCaL timed out. The [90 s control](cutoff1.json)
  verified all three SAT models in 58.79–58.92 s.

[These controls](cutoff.py) ran the compared arms concurrently on
distinct logical CPUs after the panel, with seed zero. The results
are consistent with cutoff sensitivity. Different concurrency prevents
isolating the cause of the timing changes.

## Three unscored puzzle diagnostics

All seven timed arms missed these three archived `unknown` cases.
The following investigations occurred **after the comparison**.
They changed neither the release nor any score. Unknown in the
metadata is not evidence that these answers are new to the community.

| GBD | Latest goal | Bound | Follow-up | Evidence |
|---|---:|---:|---|---|
| `65a5bf72` | 42 | 44 | UNSAT | [LRAT and corruption checks](diagnostic.json) |
| `c5905895` | 60 | 52 | SAT | [Packed model](visits.json) |
| `25cfa39c` | 49 | 45 | Excluded by a semantic proof | [Finite reachability check](closure.json), no LRAT |

The fourth unscored puzzle, `064ba3c6`, was a known SAT control sharing
a sampling hash with `6b1d903a`. All 2.7 arms checked its model at
a median 48.58 ms. Its lower bound and horizon both equal 35.

**Proof limit.** On [65a5bf72](https://benchmark-database.de/file/65a5bf7228eb1d89159bc7aa431931b9),
the stock 2.7 frontend computed the 44-step bound and stopped at a
40-step proof construction guard. In an isolated [build](horizon.py)
we raised just this guard to 48. The word, prefix-addition and
state-product caps stayed fixed. All 22 allowed goal times from 0
through 42 are even. The proof needs 43 payments. The median of
[three controller runs](diagnostic.py) was 1.232 s including emission
and 2.536 s for lrat-check. Each used the transport completion extension.
The same 159,414,696-byte LRAT was produced each time.

* Proof SHA-256 `553e13a7cf94d135d60aec46d2d6fb4b303f26745f98cddc293b894e1f0623b3`
* 1,083,932 additions comprising 852,182 RUP, 150,269 non-vacuous
  RAT and 81,481 pure-pivot additions. The strict replay took 14.65 s.
* Both checkers rejected a final hint changed to the current clause ID.

**Search limit.** On [c5905895](https://benchmark-database.de/file/c5905895a64fbbfb8a60b18bf77b7054),
the release stopped at 500,000 visits. A [separate build](visits.py)
changed only this limit to 20 million. It found a total model at
2,547,506 visits in 247 ms. The controller checked it in 183 ms.
A second run saved a witness that satisfies all 172,178 original
clauses. The saved assignment was verified from both compressed and
uncompressed input. Raising the cap by default could slow unsuccessful
searches and has no held-out timing evidence.

**Remaining slack.** For [25cfa39c](https://benchmark-database.de/file/25cfa39c61494e9e793f6c6a9ec44be3),
the lower bound alone leaves four steps of slack. The [closure check](closure.py)
uses the [clause-checked projection](../atlas27/bound.py). Every model
must follow one of the four guarded permutations at each step from
the pinned initial state. The goal clause requires the same target
at one of the listed times. We relax this to *any* time through 49.

For a control and the tuple of positions of all distinct tokens,
let H be the sum of their verified distances. Every transition
decreases H by at most one since only one departure position pays.
A state reached at time t with t + H > 49 cannot finish in time.
For the remaining states keep the earliest depth, since the relaxed
moves do not depend on time. The checker verifies the following
conditions after constructing the set.

1. The root is covered at time zero. A state is covered if it occurs
   at an equal or earlier depth in the set or the distance test excludes it.
2. All legal successors of each retained state before the horizon are
   covered one step later.
3. No retained state is the goal. The goal has H = 0 and cannot be
   excluded by the distance test at any allowed time.

Induction on path length rules out a model. The set contained 3,841
states, with 5,135 pruned queue entries. The saved counts summarize
the check. Replaying the script reconstructs and checks the set from
the original CNF. A 100,000-state budget returns an inconclusive
result, as it did on the 60-step SAT instance. Reaching the relaxed
goal does not itself certify SAT. This argument has no competition
proof file or Lean formalization.

## What was held out

The unit of comparison is a **formula**. We had seen some families and
encodings in earlier development. The [selector](select_cases.py)
read only the [seven pinned metadata snapshots](selection.json).
It excluded GBD IDs and isomorphism hashes from Main 2025 and 2026
and from 15 prior input locks. No selected ID or isomorphism hash
appeared in the tracked `np` tree at `3bf1550`. After retrieval all
51 raw SHA-256 digests differed from one another and from the
[471 archived digests](retired.json).

* **Broad, primary.** From Main 2020 through 2024, allow 72
  non-cryptographic families with known answers. Keep the first year
  per GBD ID, sort by a salted digest of the ID and take the first
  32 distinct eligible isomorphism hashes out of 905. No status quota.
  The draw contains 24 families, 11 SAT and 21 UNSAT. The frozen
  comparison pairs 2.7 with CaDiCaL against 2.5 with CaDiCaL and
  stock CaDiCaL.
* **Focus, secondary.** Take all remaining known sliding-puzzle and
  minimal-superpermutation instances after deduplication, preferring
  UNSAT when labels conflict within a hash. This picks six puzzles and
  nine packing cases, 13 SAT and two UNSAT. The targeted sample can
  measure transfer on related encodings. Pooling it with the primary
  sample would overweight those families.
* **Diagnostics only.** Keep three archive entries labelled unknown
  and one duplicate-hash SAT case. The latter, `064ba3c6`, has the
  same GBD isomorphism hash as UNSAT `6b1d903a`. Likewise the unknown
  `65a5bf72` shares a hash with SAT `31311e68`. These hashes are
  conservative sampling filters. They cannot establish an answer.
  Filenames are never used as ground truth.

## Paired protocol

[Atlas 2.7](https://github.com/GregoryMorse/NP-complete/commit/3bf1550ac416a5b2e8662cb0657edd77b671feb4)
and [Atlas 2.5](https://github.com/GregoryMorse/NP-complete/commit/c6d5abd8868cfb6cc7520cd8ba356852abc2e6c6)
reproduced the historical binary hashes. Both hosts recorded the
[identical freeze](freeze.json) before fetching the formulas. The
[runner](run.py) paired seven configurations on each input. Besides
the two Atlas releases with CaDiCaL, it ran Atlas 2.7 with Kissat and
AE-Kissat-MAB and all three stock engines. No live propagator,
symmetry rewrite or experimental wire merging was enabled.

* One Linux host per shard. The broad shard used 32 lanes and the
  focused and diagnostic shard used 19. Each input stayed on one
  logical CPU. Arms ran serially in deterministic per-input hash order
  at seed zero. The same build used GCC 11.5 and Python 3.12.7.
* Each trial had a 4,000,000,000-byte cgroup including the checker and
  file cache, with swap disabled. The aggregate cap stayed below half
  of each machine's RAM. The solve deadline of 60 s includes process
  launch, screening and proof output. Like the previous paired study,
  discovery gets 1,000 ms, longer than the controller's usual 100 ms.
  A verified transport chain permits completion by 3,000 ms from the
  start. A miss hands only the remaining time to the unchanged backend.
* Check each total assignment against the original DIMACS. Check every
  refutation against the original formula with a separate 180 s budget.
  Atlas emits text LRAT. CaDiCaL 3.1.0 uses binary LRAT with decoding
  charged to verification. Kissat 4.0.4 and AE-Kissat-MAB use binary
  DRAT. The binary writers use 64 MiB cache advice. Only a verified
  answer earns credit. Counts and summed PAR-2 are paired within each
  shard. No cross-host timing comparison enters a win or loss.
* [Input locks](inputs0.json) and [focus input locks](inputs1.json)
  bind the compressed and raw files to the freeze. Both measurement
  digests were recorded before retrieving [shard zero](measurements0.json)
  and [shard one](measurements1.json). [Receipts](receipts.json)
  preserve the archive hashes. Replays are separate from timed trials.

## Reproduction

From the repository root, audit the records and regenerate [the full
tables](RESULTS.md). This checks metadata, trial integrity and replay
summaries. The underlying proof checkers run during the experiments.

```sh
python -B -m unittest np.benchmarks.atlas29.test_panel
python -B -m np.benchmarks.atlas29.report
```

For a draw replay, pass the seven archived GBD HTML tables in year
order to `python -B -m np.benchmarks.atlas29.select_cases`. The URLs
and digests in the selection file identify exact snapshots. A changed
live table fails the digest check.

For a new timed run, use one empty disposable Linux tree per shard.
Start with release `3bf1550`, add this study directory, put the
`c6d5abd` frontend under `old/np/native_sat` and restore the
[pinned build archives](../../native_sat/README.md). For each of the
`old/` and `middle/` trees, include `np/optimality/memory.py` and an
empty `np/__init__.py` so the respective build module takes priority
over any Python package at the scratch root. Use LF endings,
a user systemd manager with cgroup v2 memory accounting, sufficient
free disk for proof files and free CPUs starting at 32. Check host
load and the half-memory condition. For each host set `shard` to
0 or 1. Compare both freeze digests before fetching, then compare the
input hashes with the corresponding archived lock.

```sh
bash np/benchmarks/atlas26/build.sh
python3 -B -m np.benchmarks.atlas29.run freeze
python3 -B -m np.benchmarks.atlas29.run fetch "$shard"
python3 -B -m np.benchmarks.atlas29.run run "$shard"
```

For [post-score replay](replay.py), also restore
`439539f1491a0b0790f82bf89a18045679665fe1` under `middle/np/native_sat`
on shard 1. Build it from `middle/` with the same compiler wrappers,
the repository root on PYTHONPATH and
`python3 -B -m np.native_sat.build --frontend-only`. Set CC and CXX to
the absolute paths of `compiler/gcc` and `compiler/g++` in the scratch
root and SOURCE_DATE_EPOCH to `1797552000` as in the build script. Run
`python3 -B -m np.benchmarks.atlas29.replay` from the scratch root
on both hosts. Replays never change the scores.

A saved witness can also be checked without compiling any solver.
Download the original GBD file linked above. For a raw or XZ file,
the checker verifies the pinned digest, reads bit i-1 of the packed
little-endian assignment for DIMACS variable i and evaluates every
clause. Use the default version for a saved 2.7 frontend model.

```sh
python -B -m np.benchmarks.atlas29.verify_model --version visits puzzle60_sat.cnf.xz
```

The timing and cap controls require completed shard scratch trees.
Run `python3 -B -m np.benchmarks.atlas29.cutoff` on each original host.
The following additional commands run on shard 1. The isolated builds
require new directories. To keep the diagnostic proof after validation,
run the wider frontend directly on the original raw file with
`--lrat --seed=0 INPUT.cnf OUTPUT.lrat`. The [diagnostic script](diagnostic.py)
corrupts only a temporary copy.

```sh
python3 -B -m np.benchmarks.atlas29.horizon
python3 -B -m np.benchmarks.atlas29.diagnostic
python3 -B -m np.benchmarks.atlas29.visits
python3 -B -m np.benchmarks.atlas29.closure
```
