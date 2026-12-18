# Atlas 1.1 on held-out Main 2026 instances

The [protocol and source hashes](README.md) cover 60 new inputs across 27 previously seen family labels. Each configuration had one run per input. Lower PAR-2 is better. The 60 s solver limit includes dispatch, conversion and proof assembly. Each uncredited run costs 120 s. Checking has a separate 300 s deadline.

| Configuration | SAT | UNSAT | Verified | PAR-2 sum (s) | Check time (s) | Peak (GiB) |
|---|---:|---:|---:|---:|---:|---:|
| CaDiCaL 3.1.0 | 7 | 1 | 8/60 | 6,339.49 | 34.42 | 11.18 |
| Kissat 4.0.4 | 10 | 4 | 14/60 | 5,812.40 | 325.29 | 5.36 |
| AE-Kissat-MAB | 8 | 3 | 11/60 | 6,104.32 | 273.78 | 5.36 |
| Atlas 1.1 + CaDiCaL | 10 | 9 | 19/60 | 5,023.90 | 35.38 | 11.18 |
| Atlas 1.0 + CaDiCaL | 10 | 5 | 15/60 | 5,503.09 | 34.36 | 11.18 |
| Atlas 1.1 + AE | 11 | 10 | 21/60 | 4,863.43 | 200.47 | 5.67 |

The peak is the maximum single-job cgroup usage across solving and checking. Check time includes recorded checker timeouts.

## Paired outcomes

Wins and losses count cases solved by exactly one side. A positive saving is a lower PAR-2 sum for the first configuration.

| First | Reference | Wins | Losses | Both | Neither | Saved (s) |
|---|---|---:|---:|---:|---:|---:|
| Atlas 1.1 + CaDiCaL | CaDiCaL 3.1.0 | 11 | 0 | 8 | 41 | +1315.59 |
| Atlas 1.1 + CaDiCaL | Atlas 1.0 + CaDiCaL | 4 | 0 | 15 | 41 | +479.19 |
| Atlas 1.1 + AE | AE-Kissat-MAB | 10 | 0 | 11 | 39 | +1240.88 |
| Atlas 1.1 + AE | Atlas 1.1 + CaDiCaL | 3 | 1 | 18 | 38 | +160.46 |
| Atlas 1.1 + CaDiCaL | Kissat 4.0.4 | 10 | 5 | 9 | 36 | +788.51 |
| Atlas 1.1 + AE | Kissat 4.0.4 | 10 | 3 | 11 | 36 | +948.97 |

## New clique-Hall refutations

All four gains over 1.0 used this route. The three stock engines and 1.0 timed out on each. Times come from the original 1.1 + CaDiCaL runs. Both 1.1 configurations and a [separate replay](confirmed.json) produced identical LRAT hashes for each input. A rectangle with k slots uses k+1 rows.

| Family | GBD | Slots | Additions | Bytes | Solve (ms) | Check (ms) |
|---|---|---:|---:|---:|---:|---:|
| graph-coloring | `981b0e85` | 12 | 6,040 | 250,787 | 15.08 | 11.60 |
| graph-coloring | `ff706804` | 15 | 11,915 | 502,985 | 62.52 | 27.29 |
| coloring | `1a3bef9e` | 24 | 49,520 | 2,437,717 | 43.77 | 77.34 |
| chnl | `a95f0373` | 30 | 97,180 | 4,702,201 | 35.99 | 122.13 |

## Routes and failures

- Atlas 1.1 + CaDiCaL recorded OOM 1, applied 1, cap 10, front 10, size 26, skip 12. Verified paths were block 1, clique-hall 4, fallback 8, field3 3, graph 1, hall 2.
- Atlas 1.0 + CaDiCaL recorded OOM 1, applied 1, cap 5, front 6, size 27, skip 20. Verified paths were block 1, fallback 8, field3 3, graph 1, hall 2.
- Atlas 1.1 + AE recorded applied 1, cap 10, front 10, size 27, skip 12. Verified paths were block 1, clique-hall 4, fallback 10, field3 3, graph 1, hall 2.

- CaDiCaL 3.1.0 recorded OOM 1, TIMEOUT 51.
- Kissat 4.0.4 recorded TIMEOUT 46.
- AE-Kissat-MAB recorded TIMEOUT 49.
- Atlas 1.1 + CaDiCaL recorded OOM 1, TIMEOUT 40.
- Atlas 1.0 + CaDiCaL recorded OOM 1, TIMEOUT 44.
- Atlas 1.1 + AE recorded TIMEOUT 39.

All six configurations missed 36 inputs (17 SAT and 19 UNSAT).

## All 60 instances

Cells give solve seconds, TO for solver timeout, CT for checker timeout or the recorded failure. Bold times identify direct frontend answers or completed certified rewrites. A and E use Atlas 1.1 with CaDiCaL or AE. P uses the frozen Atlas 1.0 with CaDiCaL. Every applied rewrite goes to plain CaDiCaL.

| Family | GBD | Truth | CaDiCaL | Kissat | AE | A | P | E |
|---|---|---|---:|---:|---:|---:|---:|---:|
| algorithm-equivalence-checking | `4f09ef86` | UNSAT | TO | 43.99 | TO | TO | TO | TO |
| algorithm-equivalence-checking | `8990b350` | UNSAT | TO | TO | TO | TO | TO | TO |
| allowable-seqence | `a78606fd` | SAT | TO | TO | TO | TO | TO | TO |
| allowable-seqence | `ca18feb7` | SAT | TO | TO | TO | TO | TO | TO |
| allowable-seqence | `d5949f26` | SAT | TO | TO | TO | TO | TO | TO |
| argumentation | `218f0ecc` | SAT | 3.62 | 0.984 | 0.929 | 3.54 | 4.33 | 1.80 |
| argumentation | `34360a67` | SAT | 4.33 | 1.06 | 1.10 | 4.62 | 4.40 | 1.29 |
| argumentation | `365a02a7` | SAT | 1.75 | 0.602 | 0.555 | 2.25 | 2.28 | 1.04 |
| boxfolding | `808d66b1` | SAT | TO | TO | TO | TO | TO | TO |
| chnl | `1fb646d2` | UNSAT | TO | TO | TO | TO | TO | TO |
| chnl | `8fcde459` | UNSAT | TO | TO | TO | **0.087** hall | **0.091** hall | **0.083** hall |
| chnl | `a95f0373` | UNSAT | TO | TO | TO | **0.036** clique-hall | TO | **0.037** clique-hall |
| clique-coloring | `4aab4f95` | UNSAT | TO | TO | TO | TO | TO | TO |
| coloring | `1a3bef9e` | UNSAT | TO | TO | TO | **0.044** clique-hall | TO | **0.045** clique-hall |
| count | `0ec6bf97` | UNSAT | TO | TO | TO | TO | TO | TO |
| count | `35e0b5a1` | UNSAT | TO | TO | TO | TO | TO | TO |
| count | `727ebce9` | UNSAT | TO | TO | TO | TO | TO | TO |
| cril-misc | `a957fdb0` | UNSAT | TO | TO | TO | TO | TO | TO |
| cril-misc | `cc42cc7a` | UNSAT | TO | TO | TO | TO | TO | TO |
| cyclic-anti-bandwidth | `1b9c3081` | SAT | TO | TO | TO | TO | TO | TO |
| cyclic-anti-bandwidth | `3b560b9e` | SAT | TO | TO | TO | TO | TO | TO |
| datapath-equivalence-checking | `211b0708` | UNSAT | TO | TO | TO | TO | TO | TO |
| datapath-equivalence-checking | `5ab5ac8d` | UNSAT | TO | TO | TO | TO | TO | TO |
| datapath-equivalence-checking | `e685a5d9` | UNSAT | TO | TO | TO | TO | TO | TO |
| exam-scheduling | `0d082b8f` | UNSAT | TO | TO | TO | TO | TO | TO |
| exam-scheduling | `c44762c4` | UNSAT | TO | TO | TO | **0.386** block | **0.373** block | **0.392** block |
| fpga-routing | `805a742e` | UNSAT | TO | 53.07 | 47.86 | **0.010** hall | **0.010** hall | **0.010** hall |
| graph-coloring | `981b0e85` | UNSAT | TO | TO | TO | **0.015** clique-hall | TO | **0.013** clique-hall |
| graph-coloring | `ba773277` | UNSAT | 46.80 | 24.08 | 28.06 | 48.77 | 46.52 | 28.76 |
| graph-coloring | `ff706804` | UNSAT | TO | TO | TO | **0.063** clique-hall | TO | **0.064** clique-hall |
| lights-out | `28dcc411` | SAT | TO | 20.50 | TO | TO | TO | TO |
| lights-out | `80b163b7` | UNSAT | TO | TO | TO | **0.012** graph | **0.013** graph | **0.011** graph |
| linear-equations | `511f1794` | SAT | TO | TO | TO | **0.030** field3 | **0.028** field3 | **0.029** field3 |
| linear-equations | `e3a132ec` | SAT | TO | TO | TO | **0.033** field3 | **0.033** field3 | **0.037** field3 |
| linear-equations | `fed3f8d3` | SAT | TO | TO | TO | **0.033** field3 | **0.028** field3 | **0.030** field3 |
| miter | `1bb9fe12` | UNSAT | TO | 12.72 | 16.50 | TO | TO | 16.97 |
| miter | `e85fb114` | SAT | OOM | 29.38 | 28.72 | OOM | OOM | 28.49 |
| multiplier-circuit-miters | `20ae1404` | UNSAT | TO | TO | TO | TO | TO | TO |
| multiplier-circuit-miters | `932e2329` | UNSAT | TO | TO | TO | TO | TO | TO |
| multiplier-circuit-miters | `a4f81648` | UNSAT | TO | TO | TO | TO | TO | TO |
| ntil | `0e068956` | SAT | TO | TO | TO | TO | TO | TO |
| ntil | `2d261a19` | SAT | TO | TO | TO | TO | TO | TO |
| ntil | `e8ccbfaa` | SAT | 15.43 | 33.97 | TO | 14.97 | 15.63 | TO |
| polynomial-multiplication | `6e8dba16` | UNSAT | TO | TO | TO | TO | TO | TO |
| quasigroup-completion | `284dec9d` | UNSAT | TO | TO | TO | TO | TO | TO |
| quasigroup-completion | `ddf6fff9` | SAT | TO | TO | TO | TO | TO | TO |
| scheduling | `37c88155` | UNSAT | TO | TO | TO | TO | TO | TO |
| school-timetabling | `2b7e8634` | SAT | TO | 19.36 | 45.12 | TO | TO | 45.37 |
| school-timetabling | `5faba478` | SAT | 13.13 | 16.81 | 11.23 | 13.49 | 13.83 | 10.45 |
| sorting-networks | `67133027` | SAT | TO | TO | TO | TO | TO | TO |
| sorting-networks | `bfc825d1` | UNSAT | TO | TO | TO | TO | TO | TO |
| sorting-networks | `c15b09b9` | SAT | TO | TO | TO | TO | TO | TO |
| stable-semantics | `2ca47af4` | SAT | TO | TO | TO | TO | TO | TO |
| stable-semantics | `6cd46641` | SAT | 2.28 | 0.731 | 0.734 | 3.27 | 3.31 | 1.80 |
| station-repacking | `6793abe9` | SAT | TO | TO | TO | TO | TO | TO |
| station-repacking | `91860f79` | SAT | 12.15 | 35.16 | 43.50 | 12.24 | 12.21 | 46.72 |
| station-repacking | `b2047f32` | SAT | TO | TO | TO | TO | TO | TO |
| xor-shifting | `a08c17f9` | SAT | TO | TO | TO | TO | TO | TO |
| xor-shifting | `a60a1383` | SAT | TO | TO | TO | TO | TO | TO |
| xor-shifting | `d4186050` | SAT | TO | TO | TO | TO | TO | TO |

[Selection](selection.json) · [Frozen source and binary digests](freeze.json) · [Input hashes 0](inputs0.json) · [Input hashes 1](inputs1.json) · [Trials 0](results11-0.json) · [Trials 1](results11-1.json)
