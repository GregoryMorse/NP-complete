# Frozen Atlas 2.7 evaluation

One seed. PAR-2 charges 120 s for each unverified answer and includes screening time.
Check seconds sum completed successful checks only. Peak is the maximum trial cgroup charge in decimal GB.
TO means solve timeout, CT checker timeout and OOM a memory kill anywhere in the trial.
Per-input cells give seconds. **Bold** indicates a checked frontend answer.
The status column gives the archived label. The final four cases are excluded from all scores.

## Broad (32)

| Arm | SAT | UNSAT | Solved | PAR-2 s | Check s | Peak GB | TO | CT | OOM | Other |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| cadical | 1 | 3 | 4 | 3499.85 | 20.70 | 4.000 | 26 | 0 | 2 | 0 |
| kissat | 0 | 7 | 7 | 3123.52 | 254.40 | 2.743 | 24 | 1 | 0 | 0 |
| ae | 3 | 7 | 10 | 2931.96 | 253.93 | 2.615 | 21 | 1 | 0 | 0 |
| 25-cadical | 1 | 6 | 7 | 3141.15 | 20.46 | 4.000 | 23 | 0 | 2 | 0 |
| 27-cadical | 1 | 6 | 7 | 3155.39 | 23.22 | 4.000 | 23 | 0 | 2 | 0 |
| 27-kissat | 0 | 9 | 9 | 2882.82 | 273.15 | 4.000 | 21 | 2 | 0 | 0 |
| 27-ae | 3 | 8 | 11 | 2756.92 | 192.22 | 2.458 | 20 | 1 | 0 | 0 |

| Left | Right | Both | Left only | Right only | Neither | Added IDs | Lost IDs |
|---|---|---:|---:|---:|---:|---|---|
| 27-cadical | 25-cadical | 7 | 0 | 0 | 25 | - | - |
| 27-cadical | cadical | 4 | 3 | 0 | 25 | 18c0eb46, 7aaf3275, 4d2f74ef | - |
| 27-kissat | kissat | 7 | 2 | 0 | 23 | 18c0eb46, 4d2f74ef | - |
| 27-ae | ae | 9 | 2 | 1 | 20 | 18c0eb46, 4d2f74ef | a33d32bb |

Shared frontend misses on the paired CaDiCaL runs include capped screens.
Times include launch and input reads. P95 uses nearest rank.

| Version | Cases | Median ms | P95 ms | Max ms | Caps |
|---|---:|---:|---:|---:|---:|
| 25-cadical | 29 | 36.56 | 1008.80 | 1016.03 | 2 |
| 27-cadical | 29 | 33.80 | 1009.90 | 1016.81 | 2 |

| Family | GBD | Status | cadical | kissat | ae | 25-cadical | 27-cadical | 27-kissat | 27-ae | 2.5 screen | 2.7 screens |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| fpga-routing | b400f236 | unsat | TO | 0.772 | 6.633 | TO | TO | 0.972 | 6.792 | miss | miss |
| planning | 7df8389c | sat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| rbsat | e99e266b | sat | 55.390 | TO | TO | 58.651 | 58.024 | TO | TO | miss | miss |
| influence-maximization | 98c53d2e | unsat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| cellular-automata | cd361d33 | sat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| coloring | 18c0eb46 | unsat | TO | TO | TO | **0.032** | **0.029** | **0.027** | **0.030** | colour-hall | colour-hall |
| hardware-verification | 727cd7c5 | unsat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| graph-isomorphism | 0a11a3dc | unsat | TO | TO | TO | TO | TO | TO | TO | cap | cap |
| baseball-lineup | 792b33e1 | sat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| hamiltonian | c3e53c35 | unsat | TO | 26.180 | 34.124 | TO | TO | 26.531 | 34.865 | miss | miss |
| hardware-model-checking | 2c7cb0ff | unsat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| software-verification | 6008b958 | unsat | OOM | TO | TO | OOM | OOM | TO | TO | miss | miss |
| maxsat-optimum | 48e9f29a | sat | TO | TO | 47.031 | TO | TO | TO | 50.274 | miss | miss |
| hypertree-decomposition | 04157f71 | unsat | OOM | TO | TO | OOM | OOM | TO | TO | cap | cap |
| software-verification | e8209cd0 | unsat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| planning | 00aefd1f | unsat | 30.131 | CT | CT | 30.380 | 42.084 | CT | CT | miss | miss |
| tseitin-formulas | ff5170c6 | unsat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| hamiltonian | d195412a | unsat | TO | 50.638 | 52.263 | TO | TO | 54.392 | 59.989 | miss | miss |
| scheduling | 62278753 | sat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| register-allocation | 7aaf3275 | unsat | TO | 1.395 | 2.206 | **0.011** | **0.010** | **0.010** | **0.009** | hall | hall |
| independent-set-reconfiguration | a4bffff2 | sat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| set-covering | a33d32bb | unsat | 53.223 | 35.653 | 59.790 | 50.863 | 54.025 | 31.427 | TO | miss | miss |
| hamiltonian | af05a6b6 | sat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| relativized-pigeon-hole | 189e5991 | unsat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| hamiltonian | b44ea915 | sat | TO | TO | 33.232 | TO | TO | TO | 32.082 | miss | miss |
| tseitin-formulas | 4d2f74ef | unsat | TO | TO | TO | **0.022** | **0.021** | **0.023** | **0.021** | graph | graph |
| software-verification | eb659cd2 | unsat | TO | TO | TO | TO | TO | CT | TO | miss | miss |
| social-golfer | 70ce0cff | sat | TO | TO | 41.677 | TO | TO | TO | 39.393 | miss | miss |
| relational-dependencies | 8932cf87 | unsat | 1.105 | 0.934 | 0.926 | 1.187 | 1.193 | 1.104 | 1.078 | miss | miss |
| hamiltonian-cycle | 7f3b4902 | sat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| planning | 2aab943d | unsat | TO | 7.947 | 14.083 | TO | TO | 8.334 | 12.382 | miss | miss |
| edit-distance | 3334919f | unsat | TO | TO | TO | TO | TO | TO | TO | miss | miss |

## Focus (15)

| Arm | SAT | UNSAT | Solved | PAR-2 s | Check s | Peak GB | TO | CT | OOM | Other |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| cadical | 2 | 0 | 2 | 1609.61 | 0.04 | 0.127 | 13 | 0 | 0 | 0 |
| kissat | 2 | 0 | 2 | 1613.49 | 0.04 | 0.122 | 13 | 0 | 0 | 0 |
| ae | 4 | 0 | 4 | 1414.92 | 0.09 | 0.120 | 11 | 0 | 0 | 0 |
| 25-cadical | 4 | 1 | 5 | 1284.64 | 0.31 | 0.127 | 10 | 0 | 0 | 0 |
| 27-cadical | 8 | 2 | 10 | 626.70 | 2.54 | 0.279 | 5 | 0 | 0 | 0 |
| 27-kissat | 8 | 2 | 10 | 644.83 | 2.55 | 0.278 | 5 | 0 | 0 | 0 |
| 27-ae | 9 | 2 | 11 | 508.39 | 2.56 | 0.279 | 4 | 0 | 0 | 0 |

| Left | Right | Both | Left only | Right only | Neither | Added IDs | Lost IDs |
|---|---|---:|---:|---:|---:|---|---|
| 27-cadical | 25-cadical | 4 | 6 | 1 | 4 | 889f6aa7, 31311e68, 3bdc1cbc, 07c3cce5, 6b1d903a, 3d8792b5 | 5584cc46 |
| 27-cadical | cadical | 2 | 8 | 0 | 5 | b2c92aeb, 889f6aa7, 31311e68, 3bdc1cbc, 07c3cce5, 6c34b703, 6b1d903a, 3d8792b5 | - |
| 27-kissat | kissat | 2 | 8 | 0 | 5 | b2c92aeb, 889f6aa7, 31311e68, 3bdc1cbc, 07c3cce5, 6c34b703, 6b1d903a, 3d8792b5 | - |
| 27-ae | ae | 4 | 7 | 0 | 4 | b2c92aeb, 31311e68, 3bdc1cbc, 07c3cce5, 6c34b703, 6b1d903a, 3d8792b5 | - |

Shared frontend misses on the paired CaDiCaL runs include capped screens.
Times include launch and input reads. P95 uses nearest rank.

| Version | Cases | Median ms | P95 ms | Max ms | Caps |
|---|---:|---:|---:|---:|---:|
| 25-cadical | 6 | 63.75 | 71.38 | 71.38 | 0 |
| 27-cadical | 6 | 84.70 | 106.71 | 106.71 | 0 |

| Family | GBD | Status | cadical | kissat | ae | 25-cadical | 27-cadical | 27-kissat | 27-ae | 2.5 screen | 2.7 screens |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| minimal-superpermutation | b2c92aeb | unsat | TO | TO | TO | **0.077** | **0.078** | **0.077** | **0.076** | packing | packing |
| minimal-superpermutation | 889f6aa7 | sat | TO | TO | 52.335 | TO | **0.017** | **0.015** | **0.016** | miss | window-model |
| minimal-superpermutation | eb09e548 | sat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| sliding-puzzle | 31311e68 | sat | TO | TO | TO | TO | **0.059** | **0.056** | **0.056** | miss | planning |
| sliding-puzzle | 3bdc1cbc | sat | TO | TO | TO | TO | **0.054** | **0.055** | **0.054** | miss | planning |
| sliding-puzzle | 07c3cce5 | sat | TO | TO | TO | TO | **0.063** | **0.065** | **0.064** | miss | planning |
| minimal-superpermutation | bf423e86 | sat | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| sliding-puzzle | 6c34b703 | sat | TO | TO | TO | **0.792** | **0.044** | **0.044** | **0.043** | planning | planning |
| minimal-superpermutation | e6510ed9 | sat | 24.851 | TO | 13.242 | 24.960 | 25.369 | TO | 13.741 | miss | miss |
| minimal-superpermutation | cac3197a | sat | TO | 46.199 | TO | TO | TO | 43.517 | TO | miss | miss |
| minimal-superpermutation | 5584cc46 | sat | TO | TO | 12.984 | 58.750 | TO | TO | 13.338 | miss | miss |
| sliding-puzzle | 6b1d903a | unsat | TO | TO | TO | TO | **0.906** | **0.896** | **0.898** | miss | transport-hall |
| sliding-puzzle | 3d8792b5 | sat | TO | TO | TO | TO | **0.049** | **0.048** | **0.048** | miss | planning |
| minimal-superpermutation | 5ea9d54e | sat | 24.759 | 7.293 | 16.356 | **0.062** | **0.061** | **0.060** | **0.059** | packing | packing |
| minimal-superpermutation | 89656622 | sat | TO | TO | TO | TO | TO | TO | TO | miss | miss |

## Diagnostic (4)

| Family | GBD | Status | cadical | kissat | ae | 25-cadical | 27-cadical | 27-kissat | 27-ae | 2.5 screen | 2.7 screens |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| sliding-puzzle | 064ba3c6 | sat | TO | TO | TO | TO | **0.047** | **0.049** | **0.049** | miss | planning |
| sliding-puzzle | c5905895 | unknown | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| sliding-puzzle | 65a5bf72 | unknown | TO | TO | TO | TO | TO | TO | TO | miss | miss |
| sliding-puzzle | 25cfa39c | unknown | TO | TO | TO | TO | TO | TO | TO | miss | miss |
