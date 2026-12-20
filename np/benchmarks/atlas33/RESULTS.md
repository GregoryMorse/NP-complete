# Atlas 3.0 held-out results

One seed. Each timeout or unverified answer costs 120 seconds in summed PAR-2. Solve times include screening and proof output. Check times sum successful checks only. Peak is the maximum trial cgroup charge in decimal GB. TO means solve timeout, CT checker timeout and OOM a memory kill anywhere in the trial.

Per-input times are seconds. **Bold** denotes a verified frontend result. The status column is the archived label. The off control is excluded from all scores.

## Broad (32)

| Arm | SAT | UNSAT | Solved | PAR-2 s | Check s | Peak GB | TO | CT | OOM | Other |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| cadical | 8 | 1 | 9 | 2943.64 | 14.70 | 4.000 | 21 | 0 | 2 | 0 |
| kissat | 8 | 2 | 10 | 2807.21 | 81.75 | 3.348 | 22 | 0 | 0 | 0 |
| ae | 8 | 2 | 10 | 2823.96 | 82.77 | 3.346 | 22 | 0 | 0 | 0 |
| 27-cadical | 8 | 3 | 11 | 2671.30 | 14.71 | 4.000 | 19 | 0 | 2 | 0 |
| 27-kissat | 9 | 3 | 12 | 2556.09 | 58.89 | 3.348 | 20 | 0 | 0 | 0 |
| 27-ae | 8 | 3 | 11 | 2633.47 | 59.63 | 3.350 | 21 | 0 | 0 | 0 |
| 30-cadical | 8 | 3 | 11 | 2669.84 | 14.90 | 4.000 | 19 | 0 | 2 | 0 |
| 30-kissat | 9 | 3 | 12 | 2561.10 | 57.29 | 3.350 | 20 | 0 | 0 | 0 |
| 30-ae | 8 | 3 | 11 | 2634.35 | 57.00 | 3.350 | 21 | 0 | 0 | 0 |

| Left | Right | Both | Left only | Right only | Neither | Added IDs | Lost IDs |
|---|---|---:|---:|---:|---:|---|---|
| 30-cadical | 27-cadical | 11 | 0 | 0 | 21 | - | - |
| 30-kissat | 27-kissat | 12 | 0 | 0 | 20 | - | - |
| 30-ae | 27-ae | 11 | 0 | 0 | 21 | - | - |
| 30-cadical | cadical | 9 | 2 | 0 | 21 | e0617083, 87040949 | - |
| 30-kissat | kissat | 10 | 2 | 0 | 20 | 89b778a6, 87040949 | - |
| 30-ae | ae | 10 | 1 | 0 | 21 | 87040949 | - |

### Conditional completion windows

A false grant is an actual 3.0 deadline extension without a verified frontend answer, even if a backend solved later. A marker on a fast answer is not a grant. Never productive means all grants of this type on that input failed. Excess sums the false grants' frontend time above the initial allowance.

| Window | Logged / scheduled | Grants | False / logged | False / granted | Inputs granted | Any false | Never productive | False excess s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| binary | 96/96 | 0 | 0/96 (0.0%) | n/a | 0/32 | 0 | 0 | 0.000 |
| support | 96/96 | 3 | 3/96 (3.1%) | 3/3 (100.0%) | 1/32 | 1 | 1 | 3.324 |

Each case has three timed 3.0 screens and one frontend-only control with both new windows disabled. Times below are frontend milliseconds.

| GBD | Family | Window | Grants | Verified on grants | Grant median | Off result | Off time |
|---|---|---|---:|---:|---:|---|---:|
| 4dfe7816 | graph-isomorphism | support | 3 | 0 | 1210.06 | TIMEOUT | 107.25 |

### Paired frontend misses

Shared misses reached UNKNOWN or timed out in both releases with the same backend. P95 uses nearest rank. Caps include conditional windows.

| Arm | Trials | Median ms | P95 ms | Max ms | Caps |
|---|---:|---:|---:|---:|---:|
| 27-cadical | 29 | 60.10 | 110.07 | 110.12 | 8 |
| 30-cadical | 29 | 59.35 | 110.89 | 1179.94 | 8 |
| 27-kissat | 29 | 60.65 | 110.29 | 110.47 | 8 |
| 30-kissat | 29 | 62.56 | 110.76 | 1210.06 | 8 |
| 27-ae | 29 | 61.43 | 109.33 | 110.56 | 8 |
| 30-ae | 29 | 57.52 | 111.49 | 1233.89 | 8 |

### Frontend attribution

Counts are checked frontend hits across three backends per release. The off control runs once. Diagnostic reruns give both frontends 15 seconds each and never change scores. Matching proof files are counted once.

| GBD | Family | 2.7 hits | 3.0 hits | Off | 2.7 replay | 3.0 replay |
|---|---|---:|---:|---|---|---|
| e0617083 | petrinet-concurrency | 3 | 3 | UNSAT | clique-hall (same proof) | clique-hall (11,915 additions) |
| 87040949 | mutilated-chessboard | 3 | 3 | UNSAT | hall (same proof) | hall (32,128 additions) |
| 73063c62 | random-graph-xorsat | 3 | 3 | SAT | factored SAT | factored SAT |

### Per-input results

| Family | GBD | Status | cadical | kissat | ae | 27-cadical | 27-kissat | 27-ae | 30-cadical | 30-kissat | 30-ae | 2.7 screens | 3.0 screens |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| maxsat-optimum | 430ba56a | sat | TO | 26.215 | 32.324 | TO | 24.890 | 32.268 | TO | 25.959 | 31.573 | miss (3) | miss (3) |
| software-verification | 81392be4 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| mutilated-chessboard | 87ec32f7 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| stedman-triples | 6a3cc897 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| argumentation | ae7e391b | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| stedman-triples | af0b8f58 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | cap (3) |
| maxsat-optimum | 3859d592 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| generic-csp | 24b93d0b | sat | 0.048 | 0.191 | 0.263 | 0.066 | 0.209 | 0.279 | 0.068 | 0.200 | 0.281 | miss (3) | miss (3) |
| argumentation | 3ff114cc | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| graph-isomorphism | 4dfe7816 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | miss (3) |
| maxsat-optimum | 7acf6cf2 | sat | 59.978 | 9.997 | TO | 58.180 | 9.791 | TO | 58.447 | 10.060 | TO | cap (3) | cap (3) |
| coloring | 78a0e76b | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| coloring | b172b4c2 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| graceful-production | 048142b6 | sat | 8.073 | 3.281 | 3.200 | 8.041 | 3.253 | 3.176 | 8.195 | 3.333 | 3.198 | miss (3) | miss (3) |
| petrinet-concurrency | e0617083 | unsat | TO | 15.768 | 20.791 | **0.012** | **0.013** | **0.012** | **0.011** | **0.013** | **0.014** | clique-hall (3) | clique-hall (3) |
| argumentation | 89b778a6 | sat | 32.049 | TO | 45.806 | 33.077 | 57.899 | 45.918 | 31.358 | 58.941 | 47.661 | miss (3) | miss (3) |
| mutilated-chessboard | 87040949 | unsat | TO | TO | TO | **0.030** | **0.029** | **0.029** | **0.033** | **0.030** | **0.029** | hall (3) | hall (3) |
| random-graph-xorsat | 73063c62 | sat | 30.989 | 50.183 | 49.975 | **0.007** | **0.007** | **0.007** | **0.007** | **0.007** | **0.007** | factored (3) | factored (3) |
| coloring | 29be431e | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| scheduling | d7627176 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| scheduling | 8bf85790 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| graceful-production | 918ca8da | sat | OOM | 10.907 | 10.249 | OOM | 11.253 | 10.717 | OOM | 10.715 | 10.411 | miss (3) | miss (3) |
| baseball-lineup | e8a18883 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| social-golfer | 8d31ec9e | sat | TO | 50.417 | TO | TO | 48.323 | TO | TO | 51.400 | TO | miss (3) | miss (3) |
| hardware-verification | bf31eea5 | unsat | 0.090 | 0.086 | 0.095 | 0.161 | 0.158 | 0.172 | 0.159 | 0.161 | 0.176 | miss (3) | miss (3) |
| scheduling | e481a97a | sat | 41.114 | TO | 21.097 | 39.941 | TO | 20.626 | 40.397 | TO | 20.743 | cap (3) | cap (3) |
| subgraph-isomorphism | 39fba358 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| relational-dependencies | a3eaa991 | sat | 0.457 | 0.163 | 0.157 | 0.565 | 0.269 | 0.266 | 0.551 | 0.277 | 0.253 | cap (3) | cap (3) |
| stedman-triples | 51d9e3f4 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | cap (3) |
| hamiltonian | 19585208 | sat | 10.846 | TO | TO | 11.220 | TO | TO | 10.618 | TO | TO | miss (3) | miss (3) |
| software-verification | aaa3654c | unsat | OOM | TO | TO | OOM | TO | TO | OOM | TO | TO | miss (3) | miss (3) |
| hamiltonian-cycle | 88a3bb78 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |

## Focus (22)

| Arm | SAT | UNSAT | Solved | PAR-2 s | Check s | Peak GB | TO | CT | OOM | Other |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| cadical | 2 | 0 | 2 | 2426.05 | 9.12 | 4.000 | 19 | 0 | 1 | 0 |
| kissat | 3 | 1 | 4 | 2235.48 | 21.80 | 2.115 | 18 | 0 | 0 | 0 |
| ae | 2 | 0 | 2 | 2453.76 | 9.14 | 2.115 | 20 | 0 | 0 | 0 |
| 27-cadical | 2 | 7 | 9 | 1587.12 | 9.65 | 4.000 | 12 | 0 | 1 | 0 |
| 27-kissat | 3 | 7 | 10 | 1509.87 | 19.11 | 2.116 | 12 | 0 | 0 | 0 |
| 27-ae | 2 | 7 | 9 | 1614.43 | 9.52 | 2.116 | 13 | 0 | 0 | 0 |
| 30-cadical | 2 | 7 | 9 | 1588.87 | 9.43 | 4.000 | 12 | 0 | 1 | 0 |
| 30-kissat | 3 | 7 | 10 | 1511.74 | 18.47 | 2.115 | 12 | 0 | 0 | 0 |
| 30-ae | 2 | 7 | 9 | 1615.50 | 9.50 | 2.116 | 13 | 0 | 0 | 0 |

| Left | Right | Both | Left only | Right only | Neither | Added IDs | Lost IDs |
|---|---|---:|---:|---:|---:|---|---|
| 30-cadical | 27-cadical | 9 | 0 | 0 | 13 | - | - |
| 30-kissat | 27-kissat | 10 | 0 | 0 | 12 | - | - |
| 30-ae | 27-ae | 9 | 0 | 0 | 13 | - | - |
| 30-cadical | cadical | 2 | 7 | 0 | 13 | c23aed72, 4a3bee9d, 07b476c8, 7a700945, 835ac60c, 36dbc206, ef673597 | - |
| 30-kissat | kissat | 4 | 6 | 0 | 12 | c23aed72, 4a3bee9d, 07b476c8, 7a700945, 835ac60c, 36dbc206 | - |
| 30-ae | ae | 2 | 7 | 0 | 13 | c23aed72, 4a3bee9d, 07b476c8, 7a700945, 835ac60c, 36dbc206, ef673597 | - |

### Conditional completion windows

A false grant is an actual 3.0 deadline extension without a verified frontend answer, even if a backend solved later. A marker on a fast answer is not a grant. Never productive means all grants of this type on that input failed. Excess sums the false grants' frontend time above the initial allowance.

| Window | Logged / scheduled | Grants | False / logged | False / granted | Inputs granted | Any false | Never productive | False excess s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| binary | 66/66 | 0 | 0/66 (0.0%) | n/a | 0/22 | 0 | 0 | 0.000 |
| support | 66/66 | 9 | 9/66 (13.6%) | 9/9 (100.0%) | 3/22 | 3 | 3 | 27.105 |

Each case has three timed 3.0 screens and one frontend-only control with both new windows disabled. Times below are frontend milliseconds.

| GBD | Family | Window | Grants | Verified on grants | Grant median | Off result | Off time |
|---|---|---|---:|---:|---:|---|---:|
| 161a7382 | graph-isomorphism | support | 3 | 0 | 4048.21 | TIMEOUT | 106.99 |
| 2748e075 | graph-isomorphism | support | 3 | 0 | 2210.82 | TIMEOUT | 107.49 |
| 519ec7e2 | graph-isomorphism | support | 3 | 0 | 3018.17 | TIMEOUT | 108.00 |

### Paired frontend misses

Shared misses reached UNKNOWN or timed out in both releases with the same backend. P95 uses nearest rank. Caps include conditional windows.

| Arm | Trials | Median ms | P95 ms | Max ms | Caps |
|---|---:|---:|---:|---:|---:|
| 27-cadical | 15 | 32.68 | 107.75 | 107.75 | 5 |
| 30-cadical | 15 | 35.76 | 4043.26 | 4043.26 | 2 |
| 27-kissat | 15 | 31.82 | 109.56 | 109.56 | 5 |
| 30-kissat | 15 | 33.53 | 4048.21 | 4048.21 | 2 |
| 27-ae | 15 | 33.45 | 109.51 | 109.51 | 5 |
| 30-ae | 15 | 35.73 | 4122.55 | 4122.55 | 2 |

### Frontend attribution

Counts are checked frontend hits across three backends per release. The off control runs once. Diagnostic reruns give both frontends 15 seconds each and never change scores. Matching proof files are counted once.

| GBD | Family | 2.7 hits | 3.0 hits | Off | 2.7 replay | 3.0 replay |
|---|---|---:|---:|---|---|---|
| c23aed72 | tseitin-formulas | 3 | 3 | UNSAT | graph (same proof) | graph (10,756 additions) |
| 4a3bee9d | tseitin-formulas | 3 | 3 | UNSAT | graph (same proof) | graph (76,932 additions) |
| 07b476c8 | tseitin-formulas | 3 | 3 | UNSAT | graph (same proof) | graph (3,724 additions) |
| 7a700945 | fpga-routing | 3 | 3 | UNSAT | hall (same proof) | hall (2,833 additions) |
| 835ac60c | tseitin-formulas | 3 | 3 | UNSAT | graph (same proof) | graph (4,656 additions) |
| 36dbc206 | tseitin-formulas | 3 | 3 | UNSAT | graph (same proof) | graph (8,736 additions) |
| ef673597 | fpga-routing | 3 | 3 | UNSAT | clique-hall (same proof) | clique-hall (1,744 additions) |

### Per-input results

| Family | GBD | Status | cadical | kissat | ae | 27-cadical | 27-kissat | 27-ae | 30-cadical | 30-kissat | 30-ae | 2.7 screens | 3.0 screens |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| graph-isomorphism | d9e9100c | sat | TO | 41.063 | TO | TO | 41.079 | TO | TO | 41.436 | TO | cap (3) | cap (3) |
| relativized-pigeon-hole | 0041051c | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| relativized-pigeon-hole | 2dd4b14a | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| tseitin-formulas | c23aed72 | unsat | TO | TO | TO | **0.007** | **0.006** | **0.007** | **0.007** | **0.007** | **0.007** | graph (3) | graph (3) |
| tseitin-formulas | 4a3bee9d | unsat | TO | TO | TO | **0.025** | **0.024** | **0.025** | **0.026** | **0.026** | **0.026** | graph (3) | graph (3) |
| relativized-pigeon-hole | 54ab5a53 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| graph-isomorphism | 161a7382 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | miss (3) |
| tseitin-formulas | 07b476c8 | unsat | TO | TO | TO | **0.004** | **0.005** | **0.004** | **0.005** | **0.005** | **0.005** | graph (3) | graph (3) |
| graph-isomorphism | 453e2197 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| graph-isomorphism | a0e98fd4 | unsat | OOM | TO | TO | OOM | TO | TO | OOM | TO | TO | miss (3) | miss (3) |
| graph-isomorphism | 2748e075 | sat | 26.006 | 27.713 | 53.631 | 26.834 | 28.436 | 54.060 | 28.573 | 29.946 | 55.126 | cap (3) | miss (3) |
| fpga-routing | 7a700945 | unsat | TO | TO | TO | **0.008** | **0.008** | **0.008** | **0.008** | **0.008** | **0.008** | hall (3) | hall (3) |
| tseitin-formulas | 0fa86232 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| graph-isomorphism | 942f082c | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| tseitin-formulas | 835ac60c | unsat | TO | TO | TO | **0.005** | **0.004** | **0.004** | **0.006** | **0.005** | **0.004** | graph (3) | graph (3) |
| tseitin-formulas | 36dbc206 | unsat | TO | TO | TO | **0.006** | **0.006** | **0.006** | **0.006** | **0.006** | **0.007** | graph (3) | graph (3) |
| relativized-pigeon-hole | faea4b57 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| relativized-pigeon-hole | 11564298 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| graph-isomorphism | 519ec7e2 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | cap (3) | miss (3) |
| graph-isomorphism | bcc62a99 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO | miss (3) | miss (3) |
| fpga-routing | ef673597 | unsat | TO | 6.604 | TO | **0.090** | **0.086** | **0.084** | **0.084** | **0.087** | **0.084** | clique-hall (3) | clique-hall (3) |
| fpga-routing | 44b249f5 | sat | 0.042 | 0.101 | 0.127 | 0.146 | 0.213 | 0.234 | 0.151 | 0.213 | 0.235 | cap (3) | cap (3) |
