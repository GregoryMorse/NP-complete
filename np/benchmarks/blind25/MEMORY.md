# What did the higher memory cap change?

**Every solver verified the same two SAT inputs at 12 GB.** Both belong to
`graceful-production`. All 24 recovered solves were on those two inputs,
across the five engines and three seeds. Neither graph-isomorphism input
finished at either budget.

This [Linux follow-up](README.md#separate-linux-memory-comparison) covers all
nine panel instances at least 100 MB in size. It uses 135 matched pairs,
with a 30 s wall limit per solver and 300 s for external proof checking.
It was designed during the Windows run and is scored independently.
The [270 records](linux.json) include the solver hashes, schedule digest,
memory counters, solver output hashes for claimed answers and verdicts.

## All 135 pairs

| At 1.8 GB | At 12 GB | Pairs |
| --- | --- | ---: |
| Kernel OOM kill | Verified SAT | 24 |
| Kernel OOM kill | Solver timeout | 60 |
| Solver timeout | Solver timeout | 42 |
| Verified SAT | Verified SAT | 6 |
| Proof check timeout | Proof check timeout | 3 |

The higher cap eliminated all 84 kernel OOM kills. Most of those runs still
exhausted the solve budget. AE-Kissat-MAB returned an UNSAT claim on
`9d7caee…` from `core-based-generator` for all three seeds at both budgets.
Each DRAT replay hit the 300 s checker deadline. All six claims earned zero
credit. A replay timeout leaves proof validity unresolved.

## Per-engine results

Each budget covers 27 trials per engine. The peak is the maximum over all
27 high-budget cgroups in decimal GB, including the worker, checker and
charged cache. Times are medians over three seeds at 12 GB for the two
solved inputs. The column headers abbreviate their GBD IDs.

| Engine | Verified at 1.8 GB | OOM kills at 1.8 GB | Verified at 12 GB | Peak GB | 032941f… (s) | 09befe1… (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CaDiCaL 3.1.0 | 0 | 24 | 6 | 4.78 | 14.87 | 8.34 |
| Atlas plain | 0 | 27 | 6 | 6.08 | 18.59 | 10.22 |
| Atlas 0.2 | 0 | 27 | 6 | 6.08 | 18.59 | 10.38 |
| Kissat 4.0.4 | 3 | 3 | 6 | 2.14 | 6.09 | 3.34 |
| AE-Kissat-MAB | 3 | 3 | 6 | 2.14 | 5.94 | 3.29 |

## What to measure next

Both Atlas modes reported **zero conflicts** on all six high-budget
successes apiece. For the larger input, Atlas took a median 18.59 s versus
14.87 s for the CaDiCaL CLI and 6.09 s for Kissat. The difference on these
cases warrants measuring time and memory before the first conflict.

[Atlas stores every clause](../../native_sat/main.cpp#L24-L51) in
[per-clause vectors](../../native_sat/atlas.hpp#L9-L16), keeps the original
for checking models, then [feeds all literals to CaDiCaL](../../native_sat/domains.cpp#L272-L277).
The larger input has 25,209,324 clauses. A useful next experiment is to
measure parsing, clause transfer, solving, and model output separately.
Compare against streaming DIMACS into the solver and rereading the file to
check the model. The observed peaks alone cannot isolate the cost of each step.

## Recheck

```sh
python3 -B -m np.benchmarks.blind25.memory_study --verify np/benchmarks/blind25/linux.json
```

The SHA-256 of the server-produced JSON is
`53c23ddd9dd0f3e82a3f13c0225f092a99709e18d43cf35902f0f98823241615`.
The source, input hashes and engine options are recorded with the trials.
