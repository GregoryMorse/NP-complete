# Atlas 0.9 regression results

All 44 inputs were already retired. [Method, versions and limitations](README.md). Each miss costs 120 seconds. Checker time is additional. The last two rows are separate follow-ups. The first factor row retains its two errors.

| Configuration | SAT | UNSAT | Verified | TO | Errors | PAR-2 sum (s) | Checks (s) | Peak GiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| CaDiCaL 3.1.0 | 5 | 0 | 5/44 | 39 | 0 | 4778.44 | 46.76 | 7.26 |
| CaDiCaL factor, original adapter | 4 | 0 | 4/44 | 38 | 2 | 4866.74 | 47.66 | 7.26 |
| 0.8 + CaDiCaL | 6 | 3 | 9/44 | 35 | 0 | 4297.87 | 47.52 | 7.26 |
| 0.8 + Kissat 4.0.4 | 6 | 5 | 11/44 | 33 | 0 | 4059.26 | 80.87 | 2.81 |
| 0.8 + AE-Kissat-MAB | 7 | 5 | 12/44 | 32 | 0 | 3974.32 | 93.05 | 2.81 |
| 0.9 + AE-Kissat-MAB | 9 | 5 | 14/44 | 30 | 0 | 3712.47 | 66.41 | 2.81 |
| CaDiCaL factor, corrected adapter | 5 | 1 | 6/44 | 38 | 0 | 4651.42 | 49.38 | 7.26 |

The check-time column omits failed checks without a recorded duration. Peak memory is the maximum job cgroup peak including file cache and checking.

## Matched cases

Times are seconds through proof assembly or model production. F and F+ denote the original and corrected factor adapters. C, K and A denote CaDiCaL, Kissat and AE. Size skips precede block discovery. TO denotes solver timeout.

| Family | C | F | 0.8 C | 0.8 K | 0.8 A | 0.9 A | F+ | 0.9 route |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| 01-integer-programming | TO | TO | TO | TO | TO | TO | TO | size |
| 2d-strip-packing | TO | TO | TO | TO | TO | TO | TO | size |
| agile | TO | TO | TO | TO | 32.644 | 31.699 | TO | cap |
| algebra | TO | TO | TO | TO | TO | TO | TO | skip |
| allowable-seqence | TO | TO | TO | TO | TO | TO | TO | size |
| antibandwidth | TO | TO | TO | TO | TO | TO | TO | size |
| automata-synchronization | TO | TO | TO | TO | TO | TO | TO | size |
| binary-tree-parity | TO | TO | TO | TO | TO | 0.012 | TO | shortened |
| bioinformatics | TO | TO | TO | 10.256 | 13.948 | 13.930 | TO | cap |
| boxfolding | TO | TO | TO | TO | TO | TO | TO | size |
| cardinality-constraints | 6.125 | ERROR | 6.267 | 11.811 | 16.507 | 16.503 | 0.739 | skip |
| chnl | TO | TO | TO | TO | TO | TO | TO | size |
| clique-formulas | TO | TO | 0.401 | 0.403 | 0.400 | 0.397 | TO | applied |
| count | TO | TO | TO | TO | TO | TO | TO | skip |
| cyclic-anti-bandwidth | TO | TO | TO | TO | TO | TO | TO | size |
| datapath-equivalence-checking | TO | TO | TO | TO | TO | TO | TO | skip |
| ecc-equivalence-checking | 31.107 | 31.656 | 31.080 | 13.968 | 13.560 | 13.603 | 40.209 | size |
| equivalence-chain-principle | TO | TO | TO | TO | TO | TO | TO | skip |
| exam-scheduling | TO | TO | TO | TO | TO | TO | TO | size |
| graph-coloring | TO | TO | TO | TO | TO | TO | TO | skip |
| greentao | TO | TO | TO | TO | TO | TO | TO | skip |
| lam-discrete-geometry | TO | TO | TO | TO | TO | TO | TO | size |
| lights-out | TO | TO | 0.010 | 0.011 | 0.010 | 0.010 | TO | factored |
| linear-equations | TO | TO | TO | TO | TO | 0.028 | TO | field3 |
| linvrinv | TO | TO | TO | TO | TO | TO | TO | skip |
| maxsat-optimum | TO | TO | TO | TO | TO | TO | TO | size |
| multiplier-circuit-miters | TO | TO | TO | TO | TO | TO | TO | skip |
| ntil | 55.767 | 29.568 | 54.119 | 28.530 | TO | TO | 26.418 | size |
| or_randxor | TO | ERROR | TO | 13.532 | 19.016 | 0.026 | 18.441 | or-parity |
| philips | TO | TO | TO | TO | TO | TO | TO | skip |
| quantum-kochen-specker | TO | TO | TO | TO | TO | TO | TO | size |
| ramsey | TO | TO | TO | TO | TO | TO | TO | cap |
| register-allocation | TO | TO | 0.010 | 0.010 | 0.009 | 0.010 | TO | hall |
| sgen-balanced | TO | TO | TO | TO | TO | TO | TO | skip |
| sliding-puzzle | TO | TO | TO | TO | 15.984 | 15.186 | TO | cap |
| social-golfer | TO | TO | TO | TO | TO | TO | TO | size |
| st-connectivity-principle | TO | TO | TO | TO | TO | TO | TO | skip |
| stable-semantics | 0.249 | 0.252 | 0.495 | 0.316 | 0.320 | 0.228 | 0.253 | size |
| subsumptiontest | 5.193 | 5.264 | 5.453 | 20.390 | 21.893 | 20.810 | 5.361 | size |
| sudoku-php | TO | TO | 0.032 | 0.031 | 0.032 | 0.031 | TO | hall |
| tensors | TO | TO | TO | TO | TO | TO | TO | skip |
| tree-decomposition | TO | TO | TO | TO | TO | TO | TO | size |
| trigonometric-functions | TO | TO | TO | TO | TO | TO | TO | size |
| xor-shifting | TO | TO | TO | TO | TO | TO | TO | skip |

## Where the old 90 ms screen spent time

Median milliseconds over three separate instrumented 0.8 runs. The first column measures input parsing and materialisation. A dash indicates a phase without an end marker. The large-input literal check can return partway through indexing. These timings exclude process launch, plan verification, emission and teardown. Graph colouring is a non-capped control.

| Family | Load | Index | Refine | Incidence | Initial search | Slice search |
|---|---:|---:|---:|---:|---:|---:|
| agile | 15.48 | 23.18 | 5.33 | 5.99 | 22.81 | 1.87 |
| antibandwidth | 15.71 | 34.14 | 7.36 | 6.01 | 30.55 | 1.92 |
| automata-synchronization | 20.55 | 27.49 | 8.38 | 7.79 | 4.06 | 0.78 |
| bioinformatics | 14.94 | 20.64 | 3.60 | 2.01 | 95.88 | 2.11 |
| boxfolding | 28.36 | 43.71 | 10.69 | 6.38 | 156.11 | 189.31 |
| chnl | 29.12 | 64.94 | 7.79 | 4.91 | 648.96 | 137.53 |
| exam-scheduling | 25.80 | 60.15 | 8.51 | 5.81 | 213.74 | 0.38 |
| graph-coloring | 2.02 | 3.44 | 0.67 | 0.58 | 6.16 | 0.66 |
| maxsat-optimum | 30.59 | 58.31 | 22.18 | 16.72 | 144.42 | 24.40 |
| ntil | 21.00 | 36.62 | 6.86 | 3.88 | 338.35 | 2.85 |
| quantum-kochen-specker | 138.88 | – | – | – | – | – |
| ramsey | 26.82 | 31.10 | 9.88 | 5.74 | 54.06 | 4.80 |
| social-golfer | 24.41 | 36.62 | 9.03 | 8.37 | 151.51 | 117.44 |
| stable-semantics | 81.11 | – | – | – | – | – |
| subsumptiontest | 244.86 | – | – | – | – | – |
