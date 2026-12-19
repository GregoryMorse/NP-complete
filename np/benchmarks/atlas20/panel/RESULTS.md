# Atlas 2.0 label-disjoint pilot

| Arm | SAT | UNSAT | Total | PAR-2 s | Check s | Peak GB |
|---|---:|---:|---:|---:|---:|---:|
| 13 | 4 | 3 | 7/17 | 1307.22 | 3.67 | 0.389 |
| 156 | 4 | 3 | 7/17 | 1308.20 | 3.71 | 0.389 |
| 20 | 4 | 3 | 7/17 | 1307.86 | 3.64 | 0.391 |
| 20-binary | 4 | 3 | 7/17 | 1308.01 | 3.64 | 0.421 |
| 20-text | 4 | 3 | 7/17 | 1312.29 | 3.42 | 0.851 |
| 20-kissat | 3 | 5 | 8/17 | 1196.08 | 142.96 | 0.339 |

PAR-2 sums elapsed solving seconds and twice the cutoff for each unverified input. Checking time is separate. Peak is the largest cgroup charge for an arm.

| Compared with 20 | Only 20 | Only comparator | Both | Neither |
|---|---:|---:|---:|---:|
| 13 | 0 | 0 | 7 | 10 |
| 156 | 0 | 0 | 7 | 10 |
| 20-binary | 0 | 0 | 7 | 10 |
| 20-text | 0 | 0 | 7 | 10 |
| 20-kissat | 1 | 2 | 6 | 8 |

| Family | Input | Answer | 13 | 156 | 20 | 20-binary | 20-text | 20-kissat | 20 route |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| auto-correlation | `ceb4b1db` | unsat | TO | TO | TO | TO | TO | TO | miss → CDCL |
| auto-correlation | `aad5bbe8` | sat | TO | TO | TO | TO | TO | TO | miss → CDCL |
| cover | `b5247278` | sat | 28.670 | 28.579 | 28.671 | 28.760 | 29.427 | TO | miss → CDCL |
| cover | `dac6f7f5` | unsat | 7.390 | 7.413 | 7.422 | 7.419 | 7.632 | 4.158 | miss → CDCL |
| dining-philosophers | `744199df` | unsat | TO | TO | TO | TO | TO | 51.211 | miss → CDCL |
| edit-distance | `273d42b3` | sat | TO | TO | TO | TO | TO | TO | miss → CDCL |
| edit-distance | `36c02f64` | unsat | TO | TO | TO | TO | TO | TO | miss → CDCL |
| minimal-superpermutation | `1b8c45c4` | sat | 50.919 | 52.184 | 51.565 | 51.553 | 54.005 | 32.137 | miss → CDCL |
| minimal-superpermutation | `e4058a36` | unsat | TO | TO | TO | TO | TO | TO | miss → CDCL |
| perfect-matching | `912b89dd` | unsat | TO | TO | TO | TO | TO | TO | miss → CDCL |
| perfect-matching | `116bae11` | unsat | 0.015 | 0.008 | 0.008 | 0.008 | 0.008 | 0.007 | component-hall |
| petrinet-concurrency | `e823071e` | unsat | TO | TO | TO | TO | TO | 21.568 | miss → CDCL |
| petrinet-concurrency | `0b348eb6` | sat | 18.484 | 18.265 | 18.469 | 18.502 | 19.518 | 3.072 | miss → CDCL |
| relational-dependencies | `3a81b9d4` | unsat | 0.745 | 0.739 | 0.720 | 0.733 | 0.736 | 3.506 | miss → CDCL |
| relational-dependencies | `31c4aacd` | sat | 1.000 | 1.017 | 1.009 | 1.036 | 0.963 | 0.424 | miss → CDCL |
| rubikcube | `446faa67` | unsat | TO | TO | TO | TO | TO | TO | miss → CDCL |
| rubikcube | `047c92e7` | unsat | TO | TO | TO | TO | TO | TO | miss → CDCL |

Timings are seconds. TO denotes the wall limit. Each input and arm ran once at seed zero.

| Arm | Frontend hits | Median frontend ms | Advised GB |
|---|---:|---:|---:|
| 13 | 1 | 46.28 | 1.611 |
| 156 | 1 | 43.05 | 1.611 |
| 20 | 1 | 46.22 | 1.611 |
| 20-binary | 1 | 48.18 | 0.000 |
| 20-text | 1 | 45.65 | 0.000 |
| 20-kissat | 1 | 45.13 | 0.940 |
