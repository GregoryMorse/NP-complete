# Atlas 1.2 on held-out Main 2026 instances

The [protocol and source hashes](README.md) cover 20 new inputs across 11 previously seen family labels. Each configuration had one run per input. Lower PAR-2 is better. The 60 s solver limit includes dispatch, conversion and proof assembly. Each uncredited run costs 120 s. Checking has a separate 300 s deadline.

| Configuration | SAT | UNSAT | Verified | PAR-2 sum (s) | Check time (s) | Peak (GiB) |
|---|---:|---:|---:|---:|---:|---:|
| CaDiCaL 3.1.0 | 5 | 0 | 5/20 | 1,838.05 | 14.72 | 1.93 |
| Kissat 4.0.4 | 5 | 1 | 6/20 | 1,705.15 | 39.78 | 1.29 |
| AE-Kissat-MAB | 5 | 1 | 6/20 | 1,781.37 | 74.78 | 1.33 |
| Atlas 1.2 + CaDiCaL | 7 | 6 | 13/20 | 877.56 | 16.30 | 1.94 |
| Atlas 1.1 + CaDiCaL | 7 | 4 | 11/20 | 1,117.44 | 15.69 | 1.93 |
| Atlas 1.2 + AE | 7 | 7 | 14/20 | 825.85 | 75.31 | 0.66 |
| Atlas 1.2 + Kissat | 7 | 6 | 13/20 | 852.01 | 16.59 | 0.64 |

The peak is the maximum single-job cgroup usage across solving and checking. Check time includes recorded checker timeouts.

## Paired outcomes

Wins and losses count cases solved by exactly one side. A positive saving is a lower PAR-2 sum for the first configuration.

| First | Reference | Wins | Losses | Both | Neither | Saved (s) |
|---|---|---:|---:|---:|---:|---:|
| Atlas 1.2 + CaDiCaL | CaDiCaL 3.1.0 | 8 | 0 | 5 | 7 | +960.49 |
| Atlas 1.2 + CaDiCaL | Atlas 1.1 + CaDiCaL | 2 | 0 | 11 | 7 | +239.87 |
| Atlas 1.2 + AE | AE-Kissat-MAB | 8 | 0 | 6 | 6 | +955.52 |
| Atlas 1.2 + Kissat | Kissat 4.0.4 | 7 | 0 | 6 | 7 | +853.14 |
| Atlas 1.2 + AE | Atlas 1.2 + CaDiCaL | 1 | 0 | 13 | 6 | +51.71 |
| Atlas 1.2 + Kissat | Atlas 1.2 + CaDiCaL | 0 | 0 | 13 | 7 | +25.56 |
| Atlas 1.2 + Kissat | Atlas 1.2 + AE | 0 | 1 | 13 | 6 | -26.15 |
| Atlas 1.2 + CaDiCaL | Kissat 4.0.4 | 7 | 0 | 6 | 7 | +827.58 |
| Atlas 1.2 + AE | Kissat 4.0.4 | 8 | 0 | 6 | 6 | +879.29 |

## Routes and failures

- Atlas 1.2 + CaDiCaL recorded cap 1, front 8, size 9, skip 2. Verified paths were clique-hall 3, fallback 5, field3 2, graph 1, modular 1, twin-hall 1.
- Atlas 1.1 + CaDiCaL recorded cap 3, front 6, size 9, skip 2. Verified paths were clique-hall 3, fallback 5, field3 2, graph 1.
- Atlas 1.2 + AE recorded cap 1, front 8, size 9, skip 2. Verified paths were clique-hall 3, fallback 6, field3 2, graph 1, modular 1, twin-hall 1.
- Atlas 1.2 + Kissat recorded cap 1, front 8, size 9, skip 2. Verified paths were clique-hall 3, fallback 5, field3 2, graph 1, modular 1, twin-hall 1.

- CaDiCaL 3.1.0 recorded TIMEOUT 15.
- Kissat 4.0.4 recorded TIMEOUT 14.
- AE-Kissat-MAB recorded TIMEOUT 14.
- Atlas 1.2 + CaDiCaL recorded TIMEOUT 7.
- Atlas 1.1 + CaDiCaL recorded TIMEOUT 9.
- Atlas 1.2 + AE recorded TIMEOUT 6.
- Atlas 1.2 + Kissat recorded TIMEOUT 7.

All seven configurations missed 6 inputs (3 SAT and 3 UNSAT).

## All 20 instances

Cells give solve seconds, TO for solver timeout, CT for checker timeout or the recorded failure. Bold times identify direct frontend answers or completed certified rewrites. A, E and K use Atlas 1.2 with CaDiCaL, AE and Kissat. P uses the frozen Atlas 1.1 with CaDiCaL. Every applied rewrite goes to plain CaDiCaL.

| Family | GBD | Truth | CaDiCaL | Kissat | AE | A | P | E | K |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| allowable-seqence | `4430d350` | SAT | TO | TO | TO | TO | TO | TO | TO |
| allowable-seqence | `aa62e8cb` | SAT | TO | TO | TO | TO | TO | TO | TO |
| argumentation | `3b608084` | SAT | 1.67 | 0.466 | 0.471 | 2.12 | 2.08 | 0.919 | 0.886 |
| argumentation | `af8248aa` | SAT | 1.21 | 0.420 | 0.384 | 2.00 | 1.99 | 1.18 | 1.20 |
| count | `58eaf620` | UNSAT | TO | TO | TO | **0.047** modular | TO | **0.048** modular | **0.046** modular |
| cyclic-anti-bandwidth | `c300445f` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| cyclic-anti-bandwidth | `dbbcaa77` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| exam-scheduling | `5d8b4774` | UNSAT | TO | TO | TO | **0.055** twin-hall | TO | **0.052** twin-hall | **0.048** twin-hall |
| exam-scheduling | `aa4e8047` | UNSAT | TO | TO | TO | **0.267** clique-hall | **0.272** clique-hall | **0.260** clique-hall | **0.273** clique-hall |
| graph-coloring | `15e666a4` | UNSAT | TO | 15.96 | TO | **0.012** clique-hall | **0.040** clique-hall | **0.011** clique-hall | **0.013** clique-hall |
| graph-coloring | `826a01aa` | UNSAT | TO | TO | TO | **0.023** clique-hall | **0.089** clique-hall | **0.024** clique-hall | **0.021** clique-hall |
| lights-out | `0efcbd10` | UNSAT | TO | TO | TO | **0.013** graph | **0.014** graph | **0.012** graph | **0.013** graph |
| lights-out | `32e344a5` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| linear-equations | `30c6fa5c` | SAT | TO | TO | TO | **0.031** field3 | **0.029** field3 | **0.027** field3 | **0.032** field3 |
| linear-equations | `aca9f4fa` | SAT | TO | TO | TO | **0.030** field3 | **0.026** field3 | **0.030** field3 | **0.030** field3 |
| ntil | `2b8cac8e` | SAT | 31.76 | 4.64 | 43.28 | 28.43 | 28.41 | 43.93 | 4.62 |
| ntil | `dc691557` | SAT | TO | TO | TO | TO | TO | TO | TO |
| school-timetabling | `48432767` | UNSAT | TO | TO | 51.41 | TO | TO | 52.53 | TO |
| stable-semantics | `8db998d5` | SAT | 2.79 | 0.783 | 0.797 | 3.50 | 3.52 | 1.53 | 1.47 |
| stable-semantics | `ee44c3f4` | SAT | 0.630 | 2.87 | 5.03 | 1.04 | 0.971 | 5.29 | 3.36 |

[Selection](selection.json) · [Frozen source and binary digests](freeze.json) · [Input hashes 0](inputs0.json) · [Input hashes 1](inputs1.json) · [Trials 0](results12-0.json) · [Trials 1](results12-1.json)
