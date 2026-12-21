# Atlas 3.4 preregistered graph transfer test

Freeze 3.3 (`6032ac1`) and 3.4 (`d5a2c46`) with the controller and
checker digests in [study 39](../atlas39/regression.py). Publish the
[generator](generate.py) and [runner](run.py) before generating any graphs
or timing the frontends. No tuning or replacement. The 2024 independent-set
pool had only four distinct graphs across nine formulas, all now retired.

## Scope

Test 32 synthetic graphs, four per family. Include connected and
disconnected instances, sparse and dense inputs, and graphs with and
without obvious clique partitions. These measure graph transfer under
one counter encoding. They do not sample industrial CNFs or unseen
counter encodings.

* Binomial graphs with 32, 36, 40 and 44 vertices at densities
  0.21, 0.28, 0.35 and 0.42.
* Cubic graphs from a cycle and a disjoint matching on the same sizes.
* Radius-320 geometric graphs on a 1,000 by 1,000 lattice at the same sizes.
* Toroidal grids of sizes 5 by 5, 5 by 7, 5 by 9 and 7 by 7.
* Line graphs of complete graphs of odd order 7 through 13.
* Four through seven independent random blocks of 16 vertices each.
* Five through eight disjoint wheels with odd rims.
* Nine through twelve cliques linked by single edges.

All orders differ from 256 and 512. Require different degree multisets
within the panel. Stop on any collision. Use an independent deletion
recurrence on bit masks to determine the exact maximum size A, with
component splitting and no clique bound. Generate two signed and shuffled
CNFs per graph using the RR185 encoding at A and A+1. Keep all thresholds,
including those that fail discovery screens. Verify the size-A witness
on the serialized CNF. Save the manifest and digests before solving.

## Scoring

Run both frontends on all 64 cases in seeded randomized order, 128 trials
on one idle CPU, no CDCL fallback. Use the same 100 ms base screen and
1,000 ms total proof window as study 39. Score an answer only with a
verified model or checked LRAT refutation. Require strict replay of each
distinct proof. Abort on a wrong answer or verification failure. Report
paired wins, losses, paths, unresolved cases and unproductive grants.
Evaluate UNSAT and SAT sides separately. A correct abstention on a SAT
control is not a solve. Coverage is primary. Timing from one trial is
descriptive only.
