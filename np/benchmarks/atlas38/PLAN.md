# Atlas 3.3 independent-set holdout

This is a focused test of the structural frontend on new formulas within
a familiar family. The broad pool stays untouched. The labels and filenames
are known. Neither the identities nor the labels are inputs to discovery.

[Selection](select_cases.py) first reproduces the complete [3.1 draw](../atlas35/selection.json)
from its seven pinned GBD metadata snapshots. Then it takes every remaining
eligible independent-set isohash outside **both** 3.1 strata. The four
[identities](selection.json) include two SAT and two UNSAT cases.
There is no replacement or filtering by size, encoding or observed runtime.

Before downloading any formula, pin [the runner](run.py), Linux binaries,
controller, checker, and selection in Git. The 3.3 code is 6032ac1 and
the comparison uses the [retired protocol](../atlas37/run.py) unchanged.
Lock the four input hashes before launching the first process.

* Compare frozen 3.2 and 3.3 with a 100 ms base budget and the existing
  extensions, plus 3.3 without proof completion. The proof deadline is
  1,000 ms total when enabled. No CDCL fallback.
* Run all three arms three times, randomized deterministically, in serial
  on one idle CPU with a 3,500,000 KiB address-space cap. Report verified
  decisions by instance, gains and losses, timing variation, misses, and
  unsuccessful extensions. Count repeats separately from instances.
* Verify every answer on the original input, including lrat-check on
  every UNSAT decision and independent strict replay per distinct proof.
  Abort on an error. Timeouts and unknowns get no credit. Do not tune
  or replace binaries after opening the panel.
