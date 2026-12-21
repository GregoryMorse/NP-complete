# Atlas 3.1 held-out results

One seed. Each timeout or unverified answer costs 120 seconds in summed PAR-2. Solve times include screening and proof output. Check times sum successful checks only. Peak is the maximum trial cgroup charge in decimal GB. TO means solve timeout, CT checker timeout and OOM a memory kill anywhere in the trial.

Per-input times are seconds. **Bold** denotes a verified frontend result. The status column is the archived label. The off control is excluded from all scores.

## Broad (32)

| Arm | SAT | UNSAT | Solved | PAR-2 s | Check s | Peak GB | TO | CT | OOM | Other |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| cadical | 5 | 3 | 8 | 3100.68 | 22.41 | 4.000 | 20 | 0 | 4 | 0 |
| kissat | 6 | 4 | 10 | 2872.74 | 298.12 | 2.761 | 22 | 0 | 0 | 0 |
| ae | 9 | 3 | 12 | 2715.89 | 169.09 | 2.757 | 20 | 0 | 0 | 0 |
| 30-cadical | 5 | 4 | 9 | 3042.55 | 38.37 | 4.000 | 19 | 0 | 4 | 0 |
| 30-kissat | 6 | 4 | 10 | 2867.89 | 287.74 | 2.757 | 22 | 0 | 0 | 0 |
| 30-ae | 9 | 3 | 12 | 2720.56 | 161.78 | 2.756 | 20 | 0 | 0 | 0 |
| 31-cadical | 5 | 4 | 9 | 3046.59 | 40.05 | 4.000 | 19 | 0 | 4 | 0 |
| 31-kissat | 7 | 4 | 11 | 2788.51 | 265.72 | 2.760 | 21 | 0 | 0 | 0 |
| 31-ae | 9 | 3 | 12 | 2713.61 | 159.67 | 2.757 | 20 | 0 | 0 | 0 |

| Left | Right | Both | Left only | Right only | Neither | Added IDs | Lost IDs |
|---|---|---:|---:|---:|---:|---|---|
| 31-cadical | 30-cadical | 9 | 0 | 0 | 23 | - | - |
| 31-kissat | 30-kissat | 10 | 1 | 0 | 21 | df4c86b3 | - |
| 31-ae | 30-ae | 12 | 0 | 0 | 20 | - | - |
| 31-cadical | cadical | 8 | 1 | 0 | 23 | e47586f8 | - |
| 31-kissat | kissat | 10 | 1 | 0 | 21 | df4c86b3 | - |
| 31-ae | ae | 12 | 0 | 0 | 20 | - | - |

### Conditional deadlines

False means a deadline was extended without a verified frontend answer. Excess sums the time above the initial allowance on those attempts. Each release screens each input once per backend. A marker alone does not count.

| Release | Window | Logged | Grants | False | False / logged | False / grants | Inputs granted | Inputs with any false | False excess s |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 30 | binary | 96 | 0 | 0 | 0.0% | n/a | 0 | 0 | 0.000 |
| 30 | support | 96 | 0 | 0 | 0.0% | n/a | 0 | 0 | 0.000 |
| 30 | planning | 96 | 0 | 0 | 0.0% | n/a | 0 | 0 | 0.000 |
| 31 | binary | 96 | 0 | 0 | 0.0% | n/a | 0 | 0 | 0.000 |
| 31 | support | 96 | 0 | 0 | 0.0% | n/a | 0 | 0 | 0.000 |
| 31 | planning | 96 | 0 | 0 | 0.0% | n/a | 0 | 0 | 0.000 |

### Shared frontend misses

Both releases returned UNKNOWN or reached a deadline with the same backend. P95 uses nearest rank.

| Arm | Trials | Median ms | P95 ms | Max ms | Timeouts |
|---|---:|---:|---:|---:|---:|
| 30-cadical | 32 | 42.26 | 110.56 | 111.48 | 12 |
| 31-cadical | 32 | 42.18 | 111.12 | 111.55 | 11 |
| 30-kissat | 32 | 41.41 | 109.83 | 110.52 | 12 |
| 31-kissat | 32 | 41.75 | 112.17 | 112.18 | 12 |
| 30-ae | 32 | 40.07 | 110.60 | 111.78 | 12 |
| 31-ae | 32 | 42.75 | 110.78 | 111.22 | 12 |

### Frontend attribution

Hits are checked frontend decisions across three backends. New time is the median successful 3.1 frontend time in ms. Off disables the binary and support extensions for a separate frontend control. Direct replays have a 15 s budget. Duplicate proofs are checked once in Python.

| GBD | Family | 3.0 hits | 3.1 hits | New time | Off | 3.1 replay | 3.0 replay |
|---|---|---:|---:|---:|---|---|---|

### Per-input results

| Family | GBD | Status | cadical | kissat | ae | 30-cadical | 30-kissat | 30-ae | 31-cadical | 31-kissat | 31-ae | 3.0 screens | 3.1 screens |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| subgraph-isomorphism | 01966a0f | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| influence-maximization | df4c86b3 | sat | 45.650 | TO | 38.642 | 47.684 | TO | 38.456 | 43.892 | 57.300 | 36.917 | cap (3) | cap (3) |
| scheduling | 7ff8c978 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| scheduling | 5b5dfab0 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| maxsat-optimum | f16b7329 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| subgraph-isomorphism | e47586f8 | unsat | TO | TO | TO | 57.581 | TO | TO | 59.534 | TO | TO | cap (3) | cap (3) |
| set-covering | 0e89b0f9 | unsat | 50.760 | 39.706 | 57.451 | 50.797 | 37.867 | 58.666 | 59.080 | 35.362 | 53.636 | miss (3) | miss (3) |
| test-configuration | 5f46b414 | unsat | 11.057 | 3.215 | 6.734 | 10.969 | 3.228 | 6.804 | 11.259 | 3.254 | 6.716 | miss (3) | miss (3) |
| hidoku | b5df8842 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| set-covering | 71758ed7 | sat | 2.725 | 13.265 | TO | 2.783 | 13.202 | TO | 2.754 | 13.331 | TO | miss (3) | miss (3) |
| random-modularity | 0fa9521f | sat | 18.066 | TO | 26.549 | 17.871 | TO | 28.000 | 17.453 | TO | 28.381 | miss (3) | miss (3) |
| set-covering | 885c0d25 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| influence-maximization | fee70ced | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| scheduling | ca6f385b | sat | TO | 46.920 | 19.238 | TO | 47.948 | 18.928 | TO | 39.611 | 21.689 | cap (3) | cap (3) |
| cellular-automata | b5028686 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| sorting-networks | 000a41cd | sat | 38.892 | 11.759 | 9.664 | 38.848 | 11.648 | 9.665 | 37.784 | 12.015 | 9.572 | cap (3) | cap (3) |
| independent-set-reconfiguration | cd7c8f8a | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| set-covering | c1324a68 | sat | 6.599 | TO | 57.580 | 6.639 | TO | 59.261 | 6.643 | TO | 57.269 | miss (3) | miss (3) |
| argumentation | 1c35c510 | unsat | 46.934 | 56.304 | TO | 49.382 | 51.879 | TO | 48.191 | 45.298 | TO | cap (3) | cap (3) |
| hypertree-decomposition | 9b811191 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| graceful-production | b24684ab | sat | OOM | 9.012 | 8.911 | OOM | 9.058 | 8.673 | OOM | 9.106 | 8.936 | miss (3) | miss (3) |
| argumentation | d7f2e4ec | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| hardware-model-checking | 36666179 | unsat | TO | 19.732 | 13.286 | TO | 19.524 | 13.420 | TO | 19.085 | 13.042 | miss (3) | miss (3) |
| argumentation | 55199d55 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| scheduling | 8e905dfa | sat | TO | 24.174 | 36.874 | TO | 24.660 | 36.866 | TO | 25.395 | 35.376 | miss (3) | miss (3) |
| independent-set-reconfiguration | cdcdc784 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| argumentation | 4214f450 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (1), miss (2) | miss (3) |
| independent-set-reconfiguration | e7c0d403 | unsat | OOM | TO | TO | OOM | TO | TO | OOM | TO | TO | miss (3) | miss (3) |
| scheduling | 002a0330 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (2), miss (1) | cap (2), miss (1) |
| coloring | c5be4096 | sat | TO | TO | 32.458 | TO | TO | 33.620 | TO | TO | 33.487 | cap (3) | cap (3) |
| graceful-production | 30ca21da | sat | OOM | 8.651 | 8.508 | OOM | 8.876 | 8.206 | OOM | 8.757 | 8.585 | miss (3) | miss (3) |
| software-verification | 603a2d6f | unsat | OOM | TO | TO | OOM | TO | TO | OOM | TO | TO | miss (3) | miss (3) |

## Focus (29)

| Arm | SAT | UNSAT | Solved | PAR-2 s | Check s | Peak GB | TO | CT | OOM | Other |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| cadical | 2 | 3 | 5 | 3001.66 | 21.94 | 0.691 | 24 | 0 | 0 | 0 |
| kissat | 1 | 4 | 5 | 2980.83 | 127.92 | 0.327 | 24 | 0 | 0 | 0 |
| ae | 1 | 4 | 5 | 3061.10 | 182.36 | 0.413 | 24 | 0 | 0 | 0 |
| 30-cadical | 2 | 11 | 13 | 2033.17 | 20.43 | 0.691 | 16 | 0 | 0 | 0 |
| 30-kissat | 1 | 11 | 12 | 2098.06 | 57.21 | 0.273 | 17 | 0 | 0 | 0 |
| 30-ae | 1 | 11 | 12 | 2164.00 | 102.89 | 0.382 | 17 | 0 | 0 | 0 |
| 31-cadical | 2 | 15 | 17 | 1495.38 | 9.02 | 0.690 | 12 | 0 | 0 | 0 |
| 31-kissat | 1 | 15 | 16 | 1614.25 | 53.61 | 0.270 | 13 | 0 | 0 | 0 |
| 31-ae | 1 | 15 | 16 | 1644.71 | 56.89 | 0.340 | 13 | 0 | 0 | 0 |

| Left | Right | Both | Left only | Right only | Neither | Added IDs | Lost IDs |
|---|---|---:|---:|---:|---:|---|---|
| 31-cadical | 30-cadical | 13 | 4 | 0 | 12 | 65ff9156, d7f381cd, fe8b1ef7, d518d21a | - |
| 31-kissat | 30-kissat | 12 | 4 | 0 | 13 | 65ff9156, d7f381cd, fe8b1ef7, d518d21a | - |
| 31-ae | 30-ae | 12 | 4 | 0 | 13 | 65ff9156, d7f381cd, fe8b1ef7, d518d21a | - |
| 31-cadical | cadical | 5 | 12 | 0 | 12 | 35789168, eede0373, 65ff9156, d7f381cd, ec84eecb, fe8b1ef7, 951a20a3, b5c3e33e, d518d21a, e8c79a0e, 9f7ec7ef, c879ee8f | - |
| 31-kissat | kissat | 5 | 11 | 0 | 13 | 35789168, eede0373, 65ff9156, d7f381cd, fe8b1ef7, 951a20a3, b5c3e33e, d518d21a, e8c79a0e, 9f7ec7ef, c879ee8f | - |
| 31-ae | ae | 5 | 11 | 0 | 13 | 35789168, eede0373, 65ff9156, d7f381cd, fe8b1ef7, 951a20a3, b5c3e33e, d518d21a, e8c79a0e, 9f7ec7ef, c879ee8f | - |

### Conditional deadlines

False means a deadline was extended without a verified frontend answer. Excess sums the time above the initial allowance on those attempts. Each release screens each input once per backend. A marker alone does not count.

| Release | Window | Logged | Grants | False | False / logged | False / grants | Inputs granted | Inputs with any false | False excess s |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 30 | binary | 87 | 0 | 0 | 0.0% | n/a | 0 | 0 | 0.000 |
| 30 | support | 87 | 0 | 0 | 0.0% | n/a | 0 | 0 | 0.000 |
| 30 | planning | 87 | 0 | 0 | 0.0% | n/a | 0 | 0 | 0.000 |
| 31 | binary | 87 | 0 | 0 | 0.0% | n/a | 0 | 0 | 0.000 |
| 31 | support | 87 | 0 | 0 | 0.0% | n/a | 0 | 0 | 0.000 |
| 31 | planning | 87 | 0 | 0 | 0.0% | n/a | 0 | 0 | 0.000 |

### Shared frontend misses

Both releases returned UNKNOWN or reached a deadline with the same backend. P95 uses nearest rank.

| Arm | Trials | Median ms | P95 ms | Max ms | Timeouts |
|---|---:|---:|---:|---:|---:|
| 30-cadical | 15 | 109.61 | 111.54 | 111.54 | 8 |
| 31-cadical | 15 | 109.53 | 111.61 | 111.61 | 10 |
| 30-kissat | 15 | 109.36 | 111.58 | 111.58 | 8 |
| 31-kissat | 15 | 108.77 | 112.13 | 112.13 | 10 |
| 30-ae | 15 | 108.90 | 110.77 | 110.77 | 9 |
| 31-ae | 15 | 109.62 | 111.96 | 111.96 | 10 |

### Frontend attribution

Hits are checked frontend decisions across three backends. New time is the median successful 3.1 frontend time in ms. Off disables the binary and support extensions for a separate frontend control. Direct replays have a 15 s budget. Duplicate proofs are checked once in Python.

| GBD | Family | 3.0 hits | 3.1 hits | New time | Off | 3.1 replay | 3.0 replay |
|---|---|---:|---:|---:|---|---|---|
| 01d142c4 | tseitin-formulas | 3 | 3 | 4.59 | UNSAT | graph (1,640 additions) | graph (same proof) |
| 35789168 | tseitin-formulas | 3 | 3 | 24.02 | UNSAT | graph (68,456 additions) | graph (same proof) |
| 8d458780 | mutilated-chessboard | 0 | 3 | 35.89 | UNSAT | implied-component (26,138 additions) | UNKNOWN |
| eede0373 | tseitin-formulas | 3 | 3 | 6.09 | UNSAT | graph (6,340 additions) | graph (same proof) |
| 65ff9156 | relativized-pigeon-hole | 0 | 3 | 9.53 | UNSAT | activation-hall (3,017 additions) | UNKNOWN |
| d7f381cd | mutilated-chessboard | 0 | 3 | 36.21 | UNSAT | implied-component (26,138 additions) | UNKNOWN |
| ec84eecb | mutilated-chessboard | 3 | 3 | 21.24 | UNSAT | hall (20,803 additions) | hall (same proof) |
| fe8b1ef7 | mutilated-chessboard | 0 | 3 | 54.70 | UNSAT | implied-component (42,221 additions) | UNKNOWN |
| 951a20a3 | perfect-matching | 3 | 3 | 6.58 | UNSAT | component-hall (4,655 additions) | component-hall (same proof) |
| b5c3e33e | perfect-matching | 3 | 3 | 9.12 | UNSAT | implied-hall (5,009 additions) | implied-hall (same proof) |
| d518d21a | relativized-pigeon-hole | 0 | 3 | 5.38 | UNSAT | activation-hall (2,958 additions) | UNKNOWN |
| e8c79a0e | perfect-matching | 3 | 3 | 12.42 | UNSAT | component-hall (11,473 additions) | component-hall (same proof) |
| 9f7ec7ef | relativized-pigeon-hole | 3 | 3 | 7.20 | UNSAT | activation-hall (14,800 additions) | activation-hall (117,028 additions) |
| c879ee8f | perfect-matching | 3 | 3 | 9.50 | UNSAT | component-hall (8,545 additions) | component-hall (same proof) |

### Per-input results

| Family | GBD | Status | cadical | kissat | ae | 30-cadical | 30-kissat | 30-ae | 31-cadical | 31-kissat | 31-ae | 3.0 screens | 3.1 screens |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| tseitin-formulas | 01d142c4 | unsat | 9.810 | 0.559 | 4.076 | **0.004** | **0.004** | **0.005** | **0.004** | **0.005** | **0.005** | graph (3) | graph (3) |
| tseitin-formulas | 35789168 | unsat | TO | TO | TO | **0.024** | **0.025** | **0.024** | **0.024** | **0.024** | **0.024** | graph (3) | graph (3) |
| maxsat-optimum | 1b0f4ff7 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| mutilated-chessboard | 8d458780 | unsat | 56.939 | 4.497 | 40.371 | 56.437 | 4.450 | 39.869 | **0.037** | **0.036** | **0.036** | miss (3) | implied-component (3) |
| maxsat-optimum | 5f24ae73 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| independent-set | 4a8285a5 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| tseitin-formulas | eede0373 | unsat | TO | TO | TO | **0.006** | **0.006** | **0.006** | **0.006** | **0.006** | **0.006** | graph (3) | graph (3) |
| cardinality-constraints | f293dc11 | unsat | 47.712 | 45.430 | 45.823 | 49.486 | 44.163 | 48.335 | 47.862 | 44.753 | 49.247 | miss (3) | miss (3) |
| relativized-pigeon-hole | 65ff9156 | unsat | TO | TO | TO | TO | TO | TO | **0.009** | **0.010** | **0.010** | miss (3) | activation-hall (3) |
| maxsat-optimum | 462664d8 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| maxsat-optimum | 94571e8a | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| independent-set | a917b02a | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| independent-set | dd5fc8da | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| cardinality-constraints | 5a0120a4 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| mutilated-chessboard | d7f381cd | unsat | TO | TO | TO | TO | TO | TO | **0.036** | **0.035** | **0.036** | miss (3) | implied-component (3) |
| relativized-pigeon-hole | eaf2f080 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (1), miss (2) | cap (3) |
| mutilated-chessboard | ec84eecb | unsat | TO | 41.042 | 55.030 | **0.023** | **0.024** | **0.023** | **0.021** | **0.021** | **0.021** | hall (3) | hall (3) |
| relativized-pigeon-hole | 23c4e178 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | cap (3) |
| mutilated-chessboard | fe8b1ef7 | unsat | TO | TO | TO | TO | TO | TO | **0.055** | **0.056** | **0.054** | miss (3) | implied-component (3) |
| perfect-matching | 951a20a3 | unsat | TO | TO | TO | **0.008** | **0.007** | **0.006** | **0.006** | **0.007** | **0.007** | component-hall (3) | component-hall (3) |
| perfect-matching | b5c3e33e | unsat | TO | TO | TO | **0.009** | **0.009** | **0.010** | **0.009** | **0.009** | **0.009** | implied-hall (3) | implied-hall (3) |
| relativized-pigeon-hole | d518d21a | unsat | TO | TO | TO | TO | TO | TO | **0.006** | **0.005** | **0.005** | miss (3) | activation-hall (3) |
| independent-set | cccee4b0 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| cardinality-constraints | 6965d536 | sat | 3.891 | 9.301 | TO | 3.857 | 9.326 | TO | 3.953 | 9.251 | TO | miss (3) | miss (3) |
| perfect-matching | e8c79a0e | unsat | TO | TO | TO | **0.012** | **0.012** | **0.012** | **0.011** | **0.013** | **0.012** | component-hall (3) | component-hall (3) |
| independent-set | 6c52aca5 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| cardinality-constraints | 02223564 | sat | 3.312 | TO | 35.799 | 3.279 | TO | 35.676 | 3.321 | TO | 35.219 | miss (3) | miss (3) |
| relativized-pigeon-hole | 9f7ec7ef | unsat | TO | TO | TO | **0.021** | **0.020** | **0.020** | **0.008** | **0.007** | **0.007** | activation-hall (3) | activation-hall (3) |
| perfect-matching | c879ee8f | unsat | TO | TO | TO | **0.009** | **0.010** | **0.009** | **0.010** | **0.010** | **0.009** | component-hall (3) | component-hall (3) |
