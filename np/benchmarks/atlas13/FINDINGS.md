# What the 300-second panel tells us

**Atlas 1.3 with CaDiCaL had the best verified score, 59 of 115.** It
also had the lowest total PAR-2 at 37,301.48 s and the lowest equally
weighted family mean at 247.82 s. The [full tables](RESULTS.md) cover
the seven arms and both cutoffs. The [interactive comparison](compare.html)
can be opened locally without a server.

## How much came from the release?

Only one input changed credit between 1.2.1 and 1.3 with CaDiCaL.
Both versions reported a frontend miss and skipped rewriting on
`12b4a08e` (Folkman). The identical CaDiCaL binary solved it at 291.817 s
behind 1.3. It timed out behind 1.2.1 and on its own. That one cutoff
crossing saved 308.18 PAR-2 seconds. Across the 58 shared solves, all
certificate or model digests were identical, and 1.3 took 43.85 s more
in aggregate. The primary saving was therefore **264.33 s**. At 60 s,
both releases solved the same 40 inputs.

A single seed and one observation per cell leave timing variance
unresolved. We found **no incremental verified solve attributable to a
new 1.3 structural path**. The 1.3 pair compiler never completed a
rewrite on this panel. The historical family labels were held out under
the [registered definition](LONG.md). They cannot establish competition
performance on new submissions.

## What did transfer?

* On `a64f3c1a` (long-learned-clauses), all three stock engines timed
  out. Every Atlas arm returned the same 201,389-byte LRAT certificate
  through the existing graph parity path. Atlas 1.3 with CaDiCaL took
  **4.63 ms** to solve and **8.80 ms** to check. This family has one
  member. It alone explains 37.50 s of the 38.92 s improvement in
  the equally weighted family mean over stock CaDiCaL.
* On `0a27eb7c` (noL), the existing slice rewrite solved in 81–82 s
  with the required CaDiCaL backend. Stock AE and Kissat timed out.
  Stock CaDiCaL solved it faster at 56.68 s. These paired wins for
  the other fallback arms combine rewriting and backend selection.
  They do not isolate a speedup from ordering.
* The three 1.3 arms together covered 64 distinct cases. The three
  stock arms together covered 63. Only the graph parity solve extended
  that union. A union counts cases solved by any arm and assumes no
  mechanism for choosing the winning arm in advance.

## Which bottleneck should Atlas 2.0 address?

Across all 805 trials, 308 models and 67 UNSAT proofs checked.
There were 316 solver timeouts, 62 solver OOMs, 51 checker timeouts
and one checker OOM. No incorrect model or proof was recorded.
The 51 cases missed by every arm comprised **41 UNSAT and 10 SAT**.

| Observed constraint | Evidence | First experiment after the freeze |
|---|---|---|
| Interval matching | All 140 trials timed out in the solver. Each 1.3 arm completed 15 block and 4 slice rewrites on 20 cases. | Inspect the actual choice domains and exclusions. Test guarded matching propagation under partial assignments with independent proof replay. |
| Hash table safety | All 52 checker resource failures occurred here. Atlas + AE produced 14 answers that hit the DRAT deadline. Seven were on cases missed by Atlas + CaDiCaL. | Measure a faster independently checked proof path or a native LRAT backend. Keep the 600 s check limit as a control. |
| Profitable robust production | Eight of the ten universally missed SAT cases occur here. | Inspect the domain representation before investing in exact-one local search. Measure verified models and dispatch cost. |

**Recommendation.** Start algorithm research on the interval-matching
misses. Compare a bounded matching pass during CDCL with a disabled
pass, an observer-only control and the frozen solver. First establish
whether supported edges or conditional Hall deficits can be recovered
from the actual encoding. Require an independently checked proof for
every UNSAT credit. A family name alone cannot establish that the
proposed inference applies.

The parallel engineering priority is certification. On the AE fallback
arm, 14 additional outputs reached the checker and all 14 timed out.
Simply counting them would raise 51 to 65, but their correctness remains
unknown. Keep 51 as the verified result. The current panel offers less
direct evidence for arithmetic normalization.

All recommendations are post-run hypotheses. The original measurements
come from [shard 0](long_results0.json) and [shard 1](long_results1.json).
Only the recorded runs enter the [scoreboard](RESULTS.md).
