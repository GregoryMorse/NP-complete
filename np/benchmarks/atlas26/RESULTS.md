# Atlas 2.5 release comparison

All 32 cases use seed zero. A solve requires a checked model or replayed proof.
PAR-2 sums solver wall time including screening, charging 120 s per unverified answer.
Check time includes only completed successful checks. Peak is the largest trial cgroup charge in decimal GB.

| Arm | SAT | UNSAT | Total | Transfer /16 | Controls /16 | PAR-2 s | Check s | Peak GB | TO | OOM | CT | Other |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| cadical | 8 | 2 | 10 | 4 | 6 | 2796.55 | 15.17 | 4.000 | 20 | 2 | 0 | 0 |
| kissat | 5 | 4 | 9 | 4 | 5 | 2952.39 | 285.55 | 4.000 | 22 | 1 | 0 | 0 |
| ae | 5 | 2 | 7 | 4 | 3 | 3165.80 | 120.13 | 4.000 | 24 | 1 | 0 | 0 |
| 20-cadical | 8 | 4 | 12 | 6 | 6 | 2561.13 | 16.40 | 4.000 | 18 | 2 | 0 | 0 |
| 20-kissat | 5 | 6 | 11 | 6 | 5 | 2707.94 | 301.46 | 4.000 | 20 | 1 | 0 | 0 |
| 20-ae | 5 | 5 | 10 | 6 | 4 | 2864.47 | 158.22 | 4.000 | 21 | 1 | 0 | 0 |
| 25-cadical | 8 | 9 | 17 | 11 | 6 | 1972.42 | 16.88 | 4.000 | 13 | 2 | 0 | 0 |
| 25-kissat | 5 | 9 | 14 | 9 | 5 | 2290.23 | 53.92 | 4.000 | 17 | 1 | 0 | 0 |
| 25-ae | 5 | 8 | 13 | 10 | 3 | 2439.07 | 8.98 | 4.000 | 18 | 1 | 0 | 0 |

## Paired outcomes

Each row compares the same backend on the same input IDs. A win or loss changes verified status.

| Left | Right | Both | Left only | Right only | Neither | Added IDs | Lost IDs |
|---|---|---:|---:|---:|---:|---|---|
| 25-cadical | 20-cadical | 12 | 5 | 0 | 15 | 0107f343, 167b7369, 1527378f, 9a296539, 747955bb | – |
| 25-cadical | cadical | 10 | 7 | 0 | 15 | 0107f343, 973d699e, 167b7369, 1527378f, 9a296539, 50d081a4, 747955bb | – |
| 25-kissat | 20-kissat | 11 | 3 | 0 | 18 | 0107f343, 1527378f, 9a296539 | – |
| 25-kissat | kissat | 9 | 5 | 0 | 18 | 0107f343, 973d699e, 1527378f, 9a296539, 50d081a4 | – |
| 25-ae | 20-ae | 9 | 4 | 1 | 18 | 0107f343, 1527378f, 9a296539, 747955bb | 73ef1e87 |
| 25-ae | ae | 7 | 6 | 0 | 19 | 0107f343, 973d699e, 1527378f, 9a296539, 50d081a4, 747955bb | – |

## Frontend cost on misses

For each release take the median frontend wall time across its three runs on an input.
Include an input only if all three screens returned unknown or reached their deadline on both releases.
Costs include process launch and input reads. P95 uses nearest rank. Caps count individual screens.

| Cases | Inputs | Version | Median ms | P95 ms | Max ms | Caps |
|---|---:|---|---:|---:|---:|---:|
| all | 25 | 20 | 32.25 | 122.81 | 177.47 | 0 |
| all | 25 | 25 | 31.86 | 162.45 | 186.48 | 0 |
| transfer | 9 | 20 | 30.34 | 177.47 | 177.47 | 0 |
| transfer | 9 | 25 | 30.85 | 186.48 | 186.48 | 0 |
| controls | 16 | 20 | 32.47 | 122.81 | 122.81 | 0 |
| controls | 16 | 25 | 33.61 | 162.45 | 162.45 | 0 |

## Per-input results

Times are seconds. Bold means a verified frontend answer. TO denotes solver timeout, CT denotes checker timeout, and OOM denotes a memory kill anywhere in the trial. A cap applies to the frontend alone.

### Transfer

| Family | GBD | Status | cadical | kissat | ae | 20-cadical | 20-kissat | 20-ae | 25-cadical | 25-kissat | 25-ae |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| planning | 51e4929a | sat | OOM | OOM | OOM | OOM | OOM | OOM | OOM | OOM | OOM |
| minimal-superpermutation | 0107f343 | unsat | TO | TO | TO | TO | TO | TO | **0.065** | **0.065** | **0.065** |
| coloring | 973d699e | unsat | TO | TO | TO | **0.027** | **0.029** | **0.028** | **0.028** | **0.028** | **0.028** |
| school-timetabling | b5cede38 | sat | 36.921 | TO | TO | 33.381 | TO | TO | 38.963 | TO | TO |
| petrinet-concurrency | 167b7369 | unsat | TO | 8.839 | 12.453 | TO | 9.292 | 12.511 | **0.260** | **0.257** | **0.258** |
| coloring | eb8a25e0 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO |
| minimal-superpermutation | 97f2d368 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO |
| automata-synchronization | ef330d1b | unsat | 0.807 | 1.220 | 0.927 | 0.807 | 1.212 | 0.940 | 0.805 | 1.198 | 0.938 |
| fpga-routing | 911cbc79 | sat | 0.293 | 0.219 | 0.411 | 0.324 | 0.252 | 0.447 | 0.314 | 0.252 | 0.447 |
| perfect-matching | 1527378f | unsat | TO | TO | TO | TO | TO | TO | **0.011** | **0.010** | **0.011** |
| sliding-puzzle | 3dbec93f | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO |
| petrinet-concurrency | ae17bcd0 | sat | 43.620 | TO | 29.415 | 43.920 | TO | 30.816 | 45.757 | TO | 31.335 |
| perfect-matching | 9a296539 | unsat | TO | TO | TO | TO | TO | TO | **0.010** | **0.009** | **0.009** |
| perfect-matching | 50d081a4 | unsat | TO | TO | TO | **0.009** | **0.008** | **0.008** | **0.009** | **0.009** | **0.008** |
| perfect-matching | 747955bb | unsat | TO | 58.698 | TO | TO | 54.787 | TO | **0.008** | **0.007** | **0.007** |
| sliding-puzzle | ceed053b | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO |

### Controls

| Family | GBD | Status | cadical | kissat | ae | 20-cadical | 20-kissat | 20-ae | 25-cadical | 25-kissat | 25-ae |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| scheduling | e4128445 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO |
| argumentation | e84b00b1 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO |
| set-covering | f35ed237 | sat | 6.281 | TO | TO | 6.244 | TO | TO | 6.310 | TO | TO |
| scheduling | f7e855b1 | sat | TO | TO | 38.188 | TO | TO | 40.681 | TO | TO | 39.880 |
| software-verification | 02f6ca52 | unsat | OOM | TO | TO | OOM | TO | TO | OOM | TO | TO |
| hgen | c4640fb5 | sat | 8.296 | 40.895 | TO | 8.916 | 38.678 | TO | 8.291 | 41.969 | TO |
| hardware-verification | a552a058 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO |
| hardware-verification | 1427381a | sat | 7.405 | 5.101 | 33.213 | 7.054 | 4.974 | 35.116 | 7.514 | 5.428 | 34.922 |
| hardware-model-checking | 6a3e3d3a | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO |
| software-verification | 5ff92b9f | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO |
| hardware-model-checking | 889b6d29 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO |
| set-covering | 73ef1e87 | unsat | 47.915 | 48.048 | TO | 55.400 | 50.193 | 53.541 | 59.052 | 51.588 | TO |
| random-csp | bd3f31c8 | sat | TO | TO | TO | TO | TO | TO | TO | TO | TO |
| argumentation | c3d8096d | sat | 1.146 | 9.811 | TO | 1.170 | 9.820 | TO | 1.136 | 9.837 | TO |
| fixed-shape-random | 1c3ead67 | sat | 3.866 | 19.555 | 51.194 | 3.879 | 18.695 | 50.384 | 3.889 | 19.570 | 51.159 |
| sgen-balanced | 790152d1 | unsat | TO | TO | TO | TO | TO | TO | TO | TO | TO |

## Structural attribution

Routes are the distinct frontend paths observed. An empty timing cell means fewer than three misses. The delta uses matching inputs and is positive when 2.5 took longer.

| Family | GBD | 2.0 path | 2.5 path | 2.0 miss ms | 2.5 miss ms | Delta ms |
|---|---|---|---|---:|---:|---:|
| argumentation | e84b00b1 | miss | miss | 52.57 | 83.95 | 31.37 |
| argumentation | c3d8096d | miss | miss | 32.25 | 35.36 | 3.10 |
| automata-synchronization | ef330d1b | miss | miss | 7.47 | 7.33 | -0.14 |
| coloring | 973d699e | colour-hall | colour-hall | – | – | – |
| coloring | eb8a25e0 | miss | miss | 94.57 | 92.13 | -2.45 |
| fixed-shape-random | 1c3ead67 | miss | miss | 21.20 | 21.89 | 0.69 |
| fpga-routing | 911cbc79 | miss | miss | 30.34 | 30.85 | 0.52 |
| hardware-model-checking | 6a3e3d3a | miss | miss | 71.98 | 95.52 | 23.54 |
| hardware-model-checking | 889b6d29 | miss | miss | 86.55 | 86.91 | 0.36 |
| hardware-verification | a552a058 | miss | miss | 47.46 | 76.36 | 28.90 |
| hardware-verification | 1427381a | miss | miss | 4.63 | 4.51 | -0.12 |
| hgen | c4640fb5 | miss | miss | 6.12 | 5.72 | -0.40 |
| minimal-superpermutation | 0107f343 | miss | packing | 8.09 | – | – |
| minimal-superpermutation | 97f2d368 | miss | miss | 22.73 | 30.53 | 7.81 |
| perfect-matching | 1527378f | miss | implied-component | 4.38 | – | – |
| perfect-matching | 9a296539 | miss | implied-component | 4.33 | – | – |
| perfect-matching | 50d081a4 | component-hall | component-hall | – | – | – |
| perfect-matching | 747955bb | miss | implied-hall | 4.57 | – | – |
| petrinet-concurrency | 167b7369 | miss | clique-hall | 260.92 | – | – |
| petrinet-concurrency | ae17bcd0 | miss | miss | 5.44 | 5.83 | 0.39 |
| planning | 51e4929a | miss | miss | 4.24 | 3.95 | -0.29 |
| random-csp | bd3f31c8 | miss | miss | 32.69 | 31.77 | -0.92 |
| scheduling | e4128445 | miss | miss | 23.48 | 22.12 | -1.36 |
| scheduling | f7e855b1 | miss | miss | 97.79 | 125.11 | 27.32 |
| school-timetabling | b5cede38 | miss | miss | 177.47 | 186.48 | 9.01 |
| set-covering | f35ed237 | miss | miss | 42.48 | 43.99 | 1.51 |
| set-covering | 73ef1e87 | miss | miss | 30.85 | 31.86 | 1.01 |
| sgen-balanced | 790152d1 | miss | miss | 5.08 | 4.25 | -0.82 |
| sliding-puzzle | 3dbec93f | miss | miss | 72.47 | 77.35 | 4.88 |
| sliding-puzzle | ceed053b | miss | miss | 80.65 | 93.18 | 12.53 |
| software-verification | 02f6ca52 | miss | miss | 3.56 | 3.78 | 0.22 |
| software-verification | 5ff92b9f | miss | miss | 122.81 | 162.45 | 39.63 |
