# Atlas 0.2 blind panel results

All 40 selected [2025 Main Track](https://satcompetition.github.io/2025/downloads.html) inputs ran under three seeds and five engines. The solve deadline was 30 s. The peak is Windows Job Object committed memory in decimal MB. It includes the worker. The second peak also includes independent checking. See the [protocol](README.md) and [per-trial records](results.json).

The first through last worker spanned 4:16:27.

## All 120 trials per engine

| Engine | Verified | SAT | UNSAT | Timeout | Other misses | Mean PAR-2 (s) | Sum PAR-2 (s) | Peak solve / overall (MB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| CaDiCaL 3.1.0 | 20 | 17 | 3 | 81 | 19 | 51.251 | 6150.08 | 1811.4 / 1811.4 |
| Kissat 4.0.4 | 21 | 17 | 4 | 90 | 9 | 51.254 | 6150.49 | 1831.9 / 1831.9 |
| Atlas plain | 20 | 17 | 3 | 73 | 27 | 51.254 | 6150.53 | 1834.2 / 1834.2 |
| Atlas 0.2 | 20 | 17 | 3 | 73 | 27 | 51.270 | 6152.43 | 1834.3 / 1834.3 |
| AE-Kissat-MAB | 18 | 14 | 4 | 92 | 10 | 51.862 | 6223.46 | 1734.8 / 1734.8 |

## Paired decisions

A win means only the left solver verified an answer on that input and seed. Both and neither refer to verified answers. Shared timeouts are a subset of neither. A negative PAR-2 difference favors the left solver.

| Left | Right | Wins | Losses | Both | Neither | Shared timeouts | Left faster on both | PAR-2 difference (s) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Atlas 0.2 | CaDiCaL 3.1.0 | 0 | 0 | 20 | 100 | 73 | 8 | 2.35 |
| Atlas 0.2 | Atlas plain | 0 | 0 | 20 | 100 | 73 | 6 | 1.90 |
| Atlas 0.2 | Kissat 4.0.4 | 6 | 7 | 14 | 93 | 69 | 5 | 1.94 |
| Atlas 0.2 | AE-Kissat-MAB | 7 | 5 | 13 | 95 | 71 | 0 | -71.02 |
| CaDiCaL 3.1.0 | Atlas plain | 0 | 0 | 20 | 100 | 73 | 4 | -0.45 |
| CaDiCaL 3.1.0 | Kissat 4.0.4 | 6 | 7 | 14 | 93 | 77 | 6 | -0.41 |
| CaDiCaL 3.1.0 | AE-Kissat-MAB | 7 | 5 | 13 | 95 | 79 | 1 | -73.38 |
| Atlas plain | Kissat 4.0.4 | 6 | 7 | 14 | 93 | 69 | 9 | 0.05 |
| Atlas plain | AE-Kissat-MAB | 7 | 5 | 13 | 95 | 71 | 5 | -72.92 |
| Kissat 4.0.4 | AE-Kissat-MAB | 4 | 1 | 17 | 98 | 88 | 5 | -72.97 |

## Verified out of six per family

Each row covers two inputs and three seeds. The selection puts only one verdict in each family. Seeds are repeated trials on the same inputs. The JSON also includes every family and seed breakdown of the paired comparisons.

| Family | Label | CaDiCaL 3.1.0 | Atlas plain | Atlas 0.2 | Kissat 4.0.4 | AE-Kissat-MAB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| algorithm-equivalence-checking | UNSAT | 0 | 0 | 0 | 0 | 0 |
| at-least-two-sol | SAT | 0 | 0 | 0 | 0 | 0 |
| bitvector | UNSAT | 3 | 3 | 3 | 3 | 3 |
| circuit-equivalence-checking | UNSAT | 0 | 0 | 0 | 0 | 0 |
| circuit-multiplier | SAT | 0 | 0 | 0 | 0 | 0 |
| core-based-generator | UNSAT | 0 | 0 | 0 | 0 | 0 |
| crafted-cec | SAT | 1 | 1 | 1 | 1 | 1 |
| cryptography-simon | SAT | 6 | 6 | 6 | 6 | 6 |
| diagnosis | UNSAT | 0 | 0 | 0 | 0 | 0 |
| edge-matching | SAT | 0 | 0 | 0 | 1 | 0 |
| fixed-shape-random | SAT | 6 | 6 | 6 | 1 | 0 |
| graceful-production | SAT | 0 | 0 | 0 | 3 | 3 |
| graph-isomorphism | UNSAT | 0 | 0 | 0 | 0 | 0 |
| grs-fp-comm | UNSAT | 0 | 0 | 0 | 0 | 0 |
| hamiltonian | SAT | 4 | 4 | 4 | 5 | 4 |
| hamiltonian-cycle | SAT | 0 | 0 | 0 | 0 | 0 |
| hardware-verification | UNSAT | 0 | 0 | 0 | 1 | 1 |
| hypertree-decomposition | SAT | 0 | 0 | 0 | 0 | 0 |
| mechanical-master-key | UNSAT | 0 | 0 | 0 | 0 | 0 |
| miter | UNSAT | 0 | 0 | 0 | 0 | 0 |

## Stability across seeds

| Engine | Seed 0 | Seed 1 | Seed 2 | Distinct inputs solved | Solved on all three seeds |
| --- | ---: | ---: | ---: | ---: | ---: |
| CaDiCaL 3.1.0 | 7 | 6 | 7 | 8 | 6 |
| Atlas plain | 7 | 6 | 7 | 8 | 6 |
| Atlas 0.2 | 7 | 6 | 7 | 8 | 6 |
| Kissat 4.0.4 | 9 | 6 | 6 | 10 | 5 |
| AE-Kissat-MAB | 8 | 5 | 5 | 8 | 5 |

## Memory accounting

Windows recorded a peak above the configured 1,800 MB on 61 trials. All received zero credit. Peaks are reported as measured, without clipping. The per-trial records include both the requested cap and observed peak.

## Other misses

These outcomes earned no solve credit. Each cost 60 s of PAR-2.

| Trial | Family | Seed | Engine | Outcome | Exit code | Peak (MB) |
| ---: | --- | ---: | --- | --- | ---: | ---: |
| 56 | hardware-verification | 0 | Atlas plain | ERROR | 1 | 1706.2 |
| 59 | hardware-verification | 0 | Atlas 0.2 | ERROR | 1 | 1707.1 |
| 66 | core-based-generator | 0 | CaDiCaL 3.1.0 | ERROR | 3 | 1811.0 |
| 67 | core-based-generator | 0 | Atlas plain | ERROR | 1 | 1689.9 |
| 70 | core-based-generator | 0 | Atlas 0.2 | ERROR | 1 | 1690.2 |
| 96 | graceful-production | 0 | Atlas 0.2 | ERROR | 1 | 1800.3 |
| 97 | graceful-production | 0 | Atlas plain | ERROR | 1 | 1800.1 |
| 98 | graceful-production | 0 | CaDiCaL 3.1.0 | ERROR | 3 | 1800.3 |
| 101 | graph-isomorphism | 0 | Atlas 0.2 | ERROR | 1 | 1800.3 |
| 104 | graph-isomorphism | 0 | Atlas plain | ERROR | 3221225725 | 1800.3 |
| 131 | core-based-generator | 0 | Atlas plain | ERROR | 1 | 1808.2 |
| 132 | core-based-generator | 0 | Atlas 0.2 | ERROR | 1 | 1807.4 |
| 133 | core-based-generator | 0 | CaDiCaL 3.1.0 | ERROR | 3 | 1811.1 |
| 134 | core-based-generator | 0 | AE-Kissat-MAB | CHECK_TIMEOUT | 20 | 1397.4 |
| 156 | hypertree-decomposition | 0 | AE-Kissat-MAB | ERROR | 3 | 1404.7 |
| 157 | hypertree-decomposition | 0 | CaDiCaL 3.1.0 | ERROR | 3 | 1800.3 |
| 158 | hypertree-decomposition | 0 | Atlas 0.2 | ERROR | 1 | 1819.3 |
| 159 | hypertree-decomposition | 0 | Kissat 4.0.4 | ERROR | 3 | 1401.1 |
| 160 | hypertree-decomposition | 0 | Atlas plain | ERROR | 1 | 1820.2 |
| 166 | hypertree-decomposition | 0 | Atlas 0.2 | ERROR | 1 | 1820.0 |
| 167 | hypertree-decomposition | 0 | CaDiCaL 3.1.0 | ERROR | 3 | 1800.3 |
| 168 | hypertree-decomposition | 0 | Atlas plain | ERROR | 1 | 1819.7 |
| 169 | hypertree-decomposition | 0 | AE-Kissat-MAB | ERROR | 3 | 1405.6 |
| 170 | hypertree-decomposition | 0 | Kissat 4.0.4 | ERROR | 3 | 1403.2 |
| 181 | graph-isomorphism | 0 | CaDiCaL 3.1.0 | ERROR | 3 | 1768.5 |
| 182 | graph-isomorphism | 0 | Atlas 0.2 | ERROR | 1 | 1805.8 |
| 185 | graph-isomorphism | 0 | Atlas plain | ERROR | 1 | 1806.6 |
| 191 | graceful-production | 0 | Atlas plain | ERROR | 1 | 1833.5 |
| 192 | graceful-production | 0 | Kissat 4.0.4 | ERROR | 3 | 1830.7 |
| 193 | graceful-production | 0 | AE-Kissat-MAB | ERROR | 3 | 1653.1 |
| 194 | graceful-production | 0 | CaDiCaL 3.1.0 | ERROR | 3 | 1800.3 |
| 195 | graceful-production | 0 | Atlas 0.2 | ERROR | 1 | 1834.3 |
| 201 | core-based-generator | 1 | CaDiCaL 3.1.0 | ERROR | 3 | 1810.9 |
| 202 | core-based-generator | 1 | Atlas 0.2 | ERROR | 1 | 1808.3 |
| 204 | core-based-generator | 1 | Atlas plain | ERROR | 1 | 1808.3 |
| 221 | graceful-production | 1 | Atlas plain | ERROR | 1 | 1834.1 |
| 222 | graceful-production | 1 | Atlas 0.2 | ERROR | 1 | 1834.1 |
| 223 | graceful-production | 1 | AE-Kissat-MAB | ERROR | 3 | 1653.8 |
| 224 | graceful-production | 1 | Kissat 4.0.4 | ERROR | 3 | 1831.9 |
| 225 | graceful-production | 1 | CaDiCaL 3.1.0 | ERROR | 3 | 1800.2 |
| 256 | graph-isomorphism | 1 | CaDiCaL 3.1.0 | ERROR | 3 | 1768.0 |
| 257 | graph-isomorphism | 1 | Atlas 0.2 | ERROR | 1 | 1805.7 |
| 258 | graph-isomorphism | 1 | Atlas plain | ERROR | 1 | 1806.4 |
| 262 | hardware-verification | 1 | Atlas plain | ERROR | 1 | 1706.7 |
| 264 | hardware-verification | 1 | Atlas 0.2 | ERROR | 1 | 1707.1 |
| 321 | core-based-generator | 1 | Atlas plain | ERROR | 1 | 1689.8 |
| 325 | core-based-generator | 1 | Atlas 0.2 | ERROR | 1 | 1690.1 |
| 341 | graph-isomorphism | 1 | Atlas plain | ERROR | 3221225725 | 1800.3 |
| 345 | graph-isomorphism | 1 | Atlas 0.2 | ERROR | 1 | 1800.2 |
| 351 | graceful-production | 1 | Atlas 0.2 | ERROR | 1 | 1800.3 |
| 353 | graceful-production | 1 | Atlas plain | ERROR | 1 | 1800.3 |
| 355 | graceful-production | 1 | CaDiCaL 3.1.0 | ERROR | 3 | 1800.2 |
| 381 | hypertree-decomposition | 1 | AE-Kissat-MAB | ERROR | 3 | 1404.8 |
| 382 | hypertree-decomposition | 1 | Kissat 4.0.4 | ERROR | 3 | 1401.3 |
| 383 | hypertree-decomposition | 1 | Atlas 0.2 | ERROR | 1 | 1819.5 |
| 384 | hypertree-decomposition | 1 | CaDiCaL 3.1.0 | ERROR | 3 | 1800.3 |
| 385 | hypertree-decomposition | 1 | Atlas plain | ERROR | 1 | 1819.0 |
| 391 | hypertree-decomposition | 1 | Kissat 4.0.4 | ERROR | 3 | 1402.4 |
| 392 | hypertree-decomposition | 1 | Atlas plain | ERROR | 1 | 1820.0 |
| 393 | hypertree-decomposition | 1 | Atlas 0.2 | ERROR | 1 | 1818.8 |
| 394 | hypertree-decomposition | 1 | AE-Kissat-MAB | ERROR | 3 | 1406.4 |
| 395 | hypertree-decomposition | 1 | CaDiCaL 3.1.0 | ERROR | 3 | 1800.3 |
| 417 | graph-isomorphism | 2 | Atlas plain | ERROR | 1 | 1805.6 |
| 419 | graph-isomorphism | 2 | Atlas 0.2 | ERROR | 1 | 1806.3 |
| 420 | graph-isomorphism | 2 | CaDiCaL 3.1.0 | ERROR | 3 | 1768.2 |
| 421 | graceful-production | 2 | CaDiCaL 3.1.0 | ERROR | 3 | 1800.2 |
| 422 | graceful-production | 2 | Atlas plain | ERROR | 1 | 1834.2 |
| 423 | graceful-production | 2 | Atlas 0.2 | ERROR | 1 | 1833.7 |
| 424 | graceful-production | 2 | AE-Kissat-MAB | ERROR | 3 | 1653.6 |
| 425 | graceful-production | 2 | Kissat 4.0.4 | ERROR | 3 | 1831.6 |
| 437 | hardware-verification | 2 | Atlas plain | ERROR | 1 | 1706.6 |
| 439 | hardware-verification | 2 | Atlas 0.2 | ERROR | 1 | 1706.8 |
| 486 | hypertree-decomposition | 2 | Atlas 0.2 | ERROR | 1 | 1819.4 |
| 487 | hypertree-decomposition | 2 | AE-Kissat-MAB | ERROR | 3 | 1404.8 |
| 488 | hypertree-decomposition | 2 | Atlas plain | ERROR | 1 | 1819.7 |
| 489 | hypertree-decomposition | 2 | Kissat 4.0.4 | ERROR | 3 | 1400.8 |
| 490 | hypertree-decomposition | 2 | CaDiCaL 3.1.0 | ERROR | 3 | 1800.3 |
| 506 | graph-isomorphism | 2 | Atlas plain | ERROR | 1 | 1800.2 |
| 508 | graph-isomorphism | 2 | Atlas 0.2 | ERROR | 1 | 1800.3 |
| 536 | core-based-generator | 2 | Atlas plain | ERROR | 1 | 1690.2 |
| 538 | core-based-generator | 2 | Atlas 0.2 | ERROR | 1 | 1690.0 |
| 552 | graceful-production | 2 | CaDiCaL 3.1.0 | ERROR | 3 | 1800.3 |
| 553 | graceful-production | 2 | Atlas plain | ERROR | 3221225725 | 1800.3 |
| 554 | graceful-production | 2 | Atlas 0.2 | ERROR | 1 | 1800.3 |
| 571 | core-based-generator | 2 | Atlas plain | ERROR | 1 | 1808.1 |
| 572 | core-based-generator | 2 | Atlas 0.2 | ERROR | 1 | 1807.6 |
| 573 | core-based-generator | 2 | CaDiCaL 3.1.0 | ERROR | 3 | 1811.4 |
| 576 | hypertree-decomposition | 2 | Kissat 4.0.4 | ERROR | 3 | 1402.9 |
| 577 | hypertree-decomposition | 2 | Atlas 0.2 | ERROR | 1 | 1820.4 |
| 578 | hypertree-decomposition | 2 | CaDiCaL 3.1.0 | ERROR | 3 | 1800.3 |
| 579 | hypertree-decomposition | 2 | Atlas plain | ERROR | 1 | 1820.2 |
| 580 | hypertree-decomposition | 2 | AE-Kissat-MAB | ERROR | 3 | 1406.4 |
