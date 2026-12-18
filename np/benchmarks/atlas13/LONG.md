# Longer evaluation plan

**Status — metadata only.** No new input has been downloaded or timed
as part of this plan. The solver release and execution environment are
still to be frozen. [long_plan.json](long_plan.json) fixes the selection
and primary settings. Its SHA-256 is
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

## Protocol to freeze before retrieving the formulas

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
