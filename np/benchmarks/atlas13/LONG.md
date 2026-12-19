# Longer evaluation plan

**Completed.** The [scoreboard](RESULTS.md) covers 805 trials across
all 115 inputs. [Receipts](long_receipts.json) identify both archives.
Each freeze was checked again on its host after the trials. The two
result digests were recorded before retrieving either archive.

**Frozen protocol.** [long_plan.json](long_plan.json) fixes the selection
and primary settings. It was committed before acquiring any inputs.
Its SHA-256 is
`6394c613a7728e20dbb7ec53c9954c008db5c6774ca799dd1fbf00563af0a06a`.

## Sampling

Use all 115 eligible records from the public GBD Main Track metadata
for [2023](https://benchmark-database.de/?context=cnf&track=main_2023)
and [2024](https://benchmark-database.de/?context=cnf&track=main_2024).
[Selection](long_panel.py) rejects any GBD ID, isomorphism hash or
exact family label appearing anywhere in the pinned
[2025](https://benchmark-database.de/?context=cnf&track=main_2025)
and [2026](https://benchmark-database.de/?context=cnf&track=main_2026)
tables. It retains the previous exclusion list and known SAT or UNSAT
labels. No ID or isomorphism hash repeats within the plan.
Reproduce with four local HTML snapshots in chronological order.

```sh
python3 -m np.benchmarks.atlas13.long_panel main23.html main24.html main25.html main26.html
```

The plan includes 88 instances from 2023 and 27 from 2024, 60 SAT and
55 UNSAT across 16 labels. Hash table safety and interval matching
supply 20 cases each. Robust production and Brent equations supply
19 each. Report family-level outcomes alongside overall totals, as
these four families alone account for 78/115 cases. Exact label
separation does not establish mathematical independence or exclude
exposure by published solvers. These are historical benchmarks.

## Preregistered protocol

* Use the seven arms listed in the plan. The direct release comparison
  fixes CaDiCaL and compares the upcoming frontend with the 1.2.1
  frontend and controller at `723d000`. Use the same pinned CaDiCaL
  3.1.0, Kissat 4.0.4 and AE-Kissat-MAB builds in each matching pair.
  Rewrites retain the CaDiCaL LRAT backend.
* One run per arm and input with seed zero yields 805 trials. Split the
  listed order across two hosts by alternating index. Run every arm of a
  case on its assigned host. Order the arms per case by the ascending
  SHA-256 of UTF-8 `atlas13-long-v1/<gbd>/<arm>`. Freeze binary, source,
  runner, checker and manifest digests before fetching. Log compressed
  and expanded hashes before starting trials. Keep any acquisition gaps
  visible and do not replace cases after seeing outcomes.
* Give solving, dispatch and proof assembly 300 seconds together.
  Check original models and independently replay LRAT or DRAT with a
  separate 600-second limit. Score each verified solve by solver wall
  time and charge every uncredited trial 600 seconds. Report checker
  time, checker failures, OOMs and timeouts separately. Retain the
  answers at 60 seconds as a secondary cutoff from the same runs.
* Check host availability first. Use isolated physical cores, no swap
  for jobs and at most ten lanes per idle 251 GiB server. Limit each
  lane to 12 billion bytes across solver and checker and keep total
  reservations below half the host RAM. Reduce concurrency if busy.
* Primary outcome is paired verified gains and losses against 1.2.1
  at fixed backend. Also compare each Atlas arm with its stock fallback.
  Report solve counts, total PAR-2, peak memory, per-family wins/losses,
  per-family mean PAR-2 and the equally weighted mean across families.
  Attribute paths from recorded executions. Keep later tuning and
  post-hoc replays separate from the frozen results.

The solve-only ceiling is 67.1 CPU-hours, or about 3.4 hours at 20
fully occupied lanes before checking, imbalance and downloads. The
combined deadline ceiling is 201.25 lane-hours. A single seed and a
300-second budget still leave competition-scale behavior uncertain.

## Execution record

The [binary and source freeze](long_freeze.json) pins Atlas 1.3 at
`567bce8` and 1.2.1 at `723d000`. Both Linux hosts built the same nine
executables from the pinned sources. All five stock and checker binaries
match the [1.2 archive](../atlas12/freeze.json). Each host passed 14
synthetic preflight trials covering both answers on every arm. Before
acquisition both produced the same freeze digest on 2026-12-19 at
02:25 UTC, `d6ec34c96ac6de55029420fa1b6fa4e16daf2e10421581ab3b383f1445728bc2`.

The [runner](long_run.py) places one case per lane and executes all seven
arms sequentially on that core. It starts each trial in a new cgroup
with swap disabled and a kernel-rounded limit of 11,999,997,952 bytes.
Ten distinct physical cores per host reserve at most 120 GB, below half
of either server's RAM. The previous release supplies its own frontend,
rewrite binary and controller. Other shared dependencies are unchanged.
The [build script](build_long.sh) normalizes compiler paths. The old
sources go under `old/np/native_sat` in a clean tree of the current
release. Use the pinned archives from the native and blind25 builders.

For replication, copy the evaluation scripts and metadata into this
tree. Use a separate directory for each shard and the same working
directory for the modules and builds. Set i to 0 or 1. Compare both
freezes before acquisition and both input locks before starting.

```sh
bash np/benchmarks/atlas13/build_long.sh
python3 -B -m np.benchmarks.atlas13.long_run smoke
python3 -B -m np.benchmarks.atlas13.long_run freeze
python3 -B -m np.benchmarks.atlas13.long_run lock "$i"
digest=$(sha256sum "np/benchmarks/atlas13/long_inputs$i.json" | cut -d' ' -f1)
python3 -B -m np.benchmarks.atlas13.long_run start "$i" "$digest"
```

The freeze command creates a new file exclusively. Use it in a fresh
replication tree without the archived `long_freeze.json`. Results are
written under `np/tmp/blind25/long_results$i.json`. Preserve the original
archive separately.
