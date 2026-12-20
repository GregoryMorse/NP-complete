# Atlas 2.5 on 32 held-out instances

**Atlas 2.5 with CaDiCaL verified 17/32, up from 12/32 with 2.0 and
10/32 with stock CaDiCaL.** Every additional solve over the older
frontend was an independently checked UNSAT proof on a transfer case.
There were no new SAT solves. The structural gains do not yet extend
to the industrial and random controls in this sample.

[Score and per-input table](RESULTS.md) · [Frozen protocol](freeze.json) ·
[Raw records](measurements.json) · [Independent replay](strict-all.json)

| Backend | Stock | Atlas 2.0 | Atlas 2.5 | 2.5 vs 2.0 wins / losses | 2.5 vs stock wins / losses | 2.5 PAR-2 s |
|---|---:|---:|---:|---:|---:|---:|
| CaDiCaL | 10 | 12 | **17** | 5 / 0 | 7 / 0 | 1,972.42 |
| Kissat | 9 | 11 | **14** | 3 / 0 | 5 / 0 | 2,290.23 |
| AE-Kissat-MAB | 7 | 10 | **13** | 4 / 1 | 6 / 0 | 2,439.07 |

All 288 trials finished. There were 54 verified SAT and 49 verified
UNSAT answers, 173 solver timeouts, 12 memory kills and no checker
failures. The stock comparisons lost zero verified solves at this cutoff.
One loss against 2.0 remains in the score.

## Which mechanisms transferred

The frontend solved the same seven inputs before any of the three
backends started. Two were already solved structurally by 2.0,
`973d699e` via colour Hall and `50d081a4` via component Hall.
The five new cases follow. Times are medians over three launches.
Each addition count includes pure-pivot introductions.

| GBD | Family | 2.5 route | Solve ms | Check ms | LRAT additions | Stock backends that solved |
|---|---|---|---:|---:|---:|---|
| `747955bb` | Perfect matching | implied-hall | 6.65 | 8.10 | 3,593 | Kissat |
| `9a296539` | Perfect matching | implied-component | 9.36 | 10.98 | 6,662 | None |
| `1527378f` | Perfect matching | implied-component | 11.25 | 12.70 | 8,398 | None |
| `0107f343` | Minimal superpermutation | packing | 65.13 | 113.27 | 146,730 | None |
| `167b7369` | Petri-net concurrency | clique-hall | 258.38 | 209.66 | 9,660 | Kissat, AE |

* The three new matching cases recovered 278, 371 and 472 exclusions
  through binary paths of maximum length 11, 11 and 12 respectively.
  The panel supplies evidence for implication recovery. None of the
  seven refutations used a Tutte barrier.
* The [packing input](https://benchmark-database.de/file/0107f34364dfff8ab062193b2c71b4de)
  uses 786 variables and 5,793 clauses. The [retired 2.5 input](../atlas25/README.md)
  used 2,052 and 3,959. The binary and one-hot versions of the same
  four-letter, length-33 problem each yield 24 demands, 30 columns, six
  groups, 49 search nodes and identical proof-step counts. Their proof
  hashes differ. This is cross-encoding transfer within a familiar task.
* The widened clique check extracted a 15-row Hall contradiction from
  1,042,700 Petri-net clauses. Kissat and AE had already solved this
  input in 8.84 and 12.45 seconds. The 2.5 proof took 481,774 bytes.
  The automaton case went to CDCL in every arm. Both sliding puzzles
  timed out. These results offer no evidence of a planning search win.

For each of the seven 2.5 proofs, all three backend arms recorded
the same hash. After scoring, [replay.py](replay.py)
regenerated all seven and matched the hashes again. The independent
[Python checker](../atlas25/strict.py) verified every step, including
the opposite-pivot clauses on RAT additions. The seven distinct
proofs total 241,359 additions in 12,044,580 bytes. This stricter second
check is outside the timed comparison.

## What the extra screening cost

For 25 inputs, both frontends missed in all three launches. On these
matched cases the median screen time moved from 32.25 to 31.86 ms,
but the nearest-rank 95th percentile rose from 122.81 to 162.45 ms.
No screen reached the cap. Summing the per-case medians gives 1.177 s
for 2.0 and 1.363 s for 2.5. The largest increase was 39.63 ms on
software-verification `5ff92b9f`. With only 25 cases that percentile
is the second-slowest input. On the 16 controls alone, medians were
32.47 and 33.61 ms.

On set-covering `73ef1e87`, 2.0 + AE solved in 53.54 s. Stock AE and
2.5 + AE timed out. Both frontends returned a miss. The 2.0 and 2.5
screens took 25.4 and 34.1 ms, respectively. Their measured difference
alone cannot account for the full wall-time gap.

A separate [timing control](cutoff.json) ran all three AE variants at
seed zero on distinct logical CPUs concurrently with a 90 s ceiling
after the panel. Stock, 2.0 and 2.5 finished in 53.38, 53.76 and
53.21 s. All three 94,123,767-byte DRAT proofs checked and matched
the original 2.0 proof byte for byte. This is consistent with cutoff
sensitivity. The changed concurrency prevents causal attribution.
These trials contribute nothing to the primary score.

## Where to go next

Fourteen cases defeated all nine arms, seven SAT and seven UNSAT.
Five come from hardware or software verification. Nine memory kills
were on the 213M-clause planning case `51e4929a` and three on software
verification `02f6ca52` with CaDiCaL. The failed backend processes
exited on signal 9. Both screens returned in under 5 ms by median on
these two inputs.

The next diagnostic should separate memory limits from search limits
on these two large cases, then measure which gates and repeated
subcircuits actually occur in the five verification misses before
choosing a normalization pass. Both sliding-puzzle cases also merit
a check of which transition recognizer condition failed. A first
target for reducing overhead is the 39.63 ms screen delta on
`5ff92b9f`. These data do not establish that arithmetic miters are
the common obstacle or that a new backend selector would pay off.
Only one case, scheduling `f7e855b1`, was solved by any arm and
missed by 2.5 with CaDiCaL. AE solved it in all three configurations.

## What this measures

The comparison uses the [2.5 frontend](https://github.com/GregoryMorse/NP-complete/commit/c6d5abd8868cfb6cc7520cd8ba356852abc2e6c6)
and the [2.0 frontend](https://github.com/GregoryMorse/NP-complete/commit/69d9875ee92dead816db8011ecfb340dc93a3b6f).
Both GCC 11.5 builds matched the historical executable hashes.
The directory name `atlas26` denotes the evaluation after 2.5.
There is no solver upgrade in this experiment.

[Selection](selection.json) used archived GBD Main 2020–2024 metadata.
Before reading the CNFs, [the selector](select_cases.py) applied
family and status quotas and chose the smallest salted hash per available slot.
It excluded GBD IDs and isomorphism hashes from the full 2025 and 2026 Main
catalogs and the earlier input locks. The 32 selected IDs and isomorphism
hashes also had no occurrences in the tracked `np` tree at `c6d5abd`.
The decompressed file hashes differ from the 439 prior records in 14 locks.
This is **instance holdout**. Labels and encodings can recur. Distinct
hashes do not prove semantic independence.

* The 16 transfer cases emphasize matching, transitions, packing and
  related assignment problems. Four are perfect-matching formulas.
* The 16 controls include industrial verification, scheduling, random
  and combinatorial families. Controls are eligible for structural solves.
  The allowlist excludes cryptographic targets.
* Overall there are 16 SAT and 16 UNSAT cases from 19 labels.
  The years 2020 through 2024 contribute 4, 11, 7, 4 and 6 respectively.
  The largest input is a 213,271,989-clause planning formula.

The [freeze](freeze.json) fixes the selection hash, code, binaries and
budgets before [input retrieval](inputs.json). The raw [trial records](measurements.json)
link back to that input lock. Each solver gets 60 seconds including screening
and fallback. An independent checker has a separate 180 seconds per answer.
The [controller](../../native_sat/route.py) invokes each stock backend
unchanged on the original CNF. Both screens have a 1 s initial allowance.
The 2.5 transport-ready signal can extend the total frontend budget to 3 s
within the same 60 s. Results measure the deployed frontend plus its budget.
No symmetry rewrite, opt-in live search or backend portfolio runs here.

The [runner](run.py) crosses three frontend choices with CaDiCaL 3.1.0,
Kissat 4.0.4 and AE-Kissat-MAB. Each input runs its nine trials in a
deterministic hash order on a single logical CPU with seed zero.
Up to 32 inputs run at once on a shared 128-CPU Linux host. Each trial
has its own 4,000,000,000-byte cgroup including the checker and file cache,
with swap disabled and nice level 15. The combined trial limits plus 2 GB
of headroom fit below half of physical RAM. The memory limit is lower
than in the earlier 6 GB and 12 GB studies.

SAT requires evaluation of the model on the input. UNSAT requires
`lrat-check` on a frontend proof or decoded CaDiCaL proof, or
`drat-trim -i` on binary Kissat / AE output. Backends use 64 MiB
file-cache advice. Frontend proofs are text LRAT. Trial records include
hashes of successful proofs, timings and path counters. The runner
discards temporary proofs and models after checking. Regeneration requires
the original inputs and executables. PAR-2 charges twice the solver limit
for every unverified trial. It excludes checker time. The OOM flag covers
the whole cgroup and alone cannot identify which process ran out of memory.

## Retired dining-philosophers diagnostic

[744199df](https://benchmark-database.de/file/744199dff0b9d2fc6f3f5b73d0f924c1)
was examined **outside the panel**. [The diagnostic](dining.py) propagated
920 fixed variables and identified 994 signed binary-equivalence aliases.
There are 8,455 remaining variables. The 1,053 exact-one ternaries found
by binary reachability form 1,005 connected components when rows touch
through shared variables. Of these, 967 are isolated triples. Only 39 of
the 3,111 participating variables occur in more than one such row.

Keeping all 16,105 binary clauses, all 1,053 recovered choices, all 287
complete ternary XOR tables and the width-11 demand gives 18,307 clauses.
That graph has two components of 8,407 and 48 variables. A [saved bit
assignment](dining.json) satisfies **the entire relaxation**. This rules
out any sound contradiction based solely on those retained premises,
including Hall and modular sums of the recovered choices.

Each of the 6,911 omitted ternaries has exactly one gate center. For
example, `(x y z)` paired with `(-x -y)` and `(-x -z)` defines
`x = !y AND !z`. The witness violates 700 of those omitted clauses.
The full instance remains UNSAT. Invariants using omitted gate constraints
are still possible. The diagnostic gives no reason to add a specialized
matching pass here.

## Reproduction

Run these from the repository root to audit the saved records and
regenerate the tables. The archive checks test record integrity and
certificate metadata. Native proof replay took place during the run.

```sh
python -B -m unittest np.benchmarks.atlas26.test_panel
python -B -X utf8 -m np.benchmarks.atlas26.report
python -B -m np.benchmarks.atlas26.dining /path/to/744199dff0b9d2fc6f3f5b73d0f924c1.cnf --replay
```

For a selection replay, supply the seven saved GBD HTML tables to
`python -B -m np.benchmarks.atlas26.select_cases` in chronological
order. [The metadata addresses and SHA-256 pins](selection.json)
identify the exact snapshots. A changed live table is rejected.

For a new timed run, use an empty Linux scratch tree with the release
sources, this study directory, the old frontend tree under
`old/np/native_sat` and the [pinned build archives](../../native_sat/README.md).
Keep the release checkout at `c6d5abd` apart from this study. Use LF
line endings. The controller checks hashes, creates new top-level lock
files and refuses to overwrite a trial. Check machine load, available
disk, cgroup v2 user scopes and the half-memory condition first.

```sh
bash np/benchmarks/atlas26/build.sh
python3 -B -m np.benchmarks.atlas26.run freeze
python3 -B -m np.benchmarks.atlas26.run fetch
python3 -B -m np.benchmarks.atlas26.run run
```

Compare the two new locks with the archived ones before interpreting
any new timings. After scoring, `python3 -B -m np.benchmarks.atlas26.replay`
regenerates the size-bounded frontend proofs and checks their hashes and
steps. The additional `python3 -B -m np.benchmarks.atlas26.cutoff`
control runs only the fixed set-covering case in three concurrent 4 GB
scopes. A replay uses an already exposed panel.
