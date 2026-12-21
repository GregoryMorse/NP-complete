# Paired scores on 120 competition inputs

Each column uses Atlas with the indicated backend. Solve and check times are seconds. PAR-2 charges 120 s for each input without a verified answer. Check time sums successful checks only. Peak cgroup charge is in decimal GB.

| Backend | SAT | UNSAT | Total | Front | PAR-2 | Check | Peak | TO | OOM | CT | CM | Other |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| CaDiCaL | 18 | 22 | 40 | 14 | 9992.89 | 40.11 | 4.000 | 68 | 12 | 0 | 0 | 0 |
| Kissat | 18 | 22 | 40 | 14 | 10033.32 | 251.11 | 4.000 | 74 | 5 | 1 | 0 | 0 |
| AE | 17 | 23 | 40 | 14 | 10077.06 | 225.26 | 4.000 | 75 | 5 | 0 | 0 | 0 |

TO is a solve timeout. OOM is a solver memory kill. CT and CM are checker timeouts and memory kills. Each failed check receives zero credit.

| Left | Right | Both | Left only | Right only | Neither |
|---|---|---:|---:|---:|---:|
| cadical | kissat | 34 | 6 | 6 | 74 |
| cadical | ae | 34 | 6 | 6 | 74 |
| kissat | ae | 34 | 6 | 6 | 74 |

| Backend | Verified by this arm alone | Missed |
|---|---:|---:|
| CaDiCaL | 3 | 80 |
| Kissat | 3 | 80 |
| AE | 3 | 80 |

The union has 49 verified answers and leaves 71 shared misses. This is an oracle comparison. Each row has only one actual backend per trial.

## Coverage by input slice

The status split uses the original metadata, including cases with unknown status. Prior means a GBD ID or isohash occurred in a listed earlier input lock.

| Slice | Inputs | CaDiCaL | Kissat | AE | Union | Shared misses |
|---|---:|---:|---:|---:|---:|---:|
| year 2020 | 16 | 3 | 4 | 3 | 6 | 10 |
| year 2021 | 21 | 7 | 7 | 8 | 9 | 12 |
| year 2022 | 13 | 2 | 1 | 2 | 3 | 10 |
| year 2023 | 15 | 6 | 6 | 5 | 7 | 8 |
| year 2024 | 18 | 7 | 7 | 8 | 8 | 10 |
| year 2025 | 20 | 8 | 9 | 8 | 9 | 11 |
| year 2026 | 17 | 7 | 6 | 6 | 7 | 10 |
| result sat | 50 | 18 | 18 | 17 | 25 | 25 |
| result unknown | 15 | 2 | 2 | 2 | 2 | 13 |
| result unsat | 55 | 20 | 20 | 21 | 22 | 33 |
| prior False | 90 | 26 | 26 | 27 | 34 | 56 |
| prior True | 30 | 14 | 14 | 13 | 15 | 15 |

## Exploratory groupings

These two groups were chosen after scoring. Each counts distinct inputs. All TO means all three solvers timed out. The last three columns use archive labels on shared misses.

| Labels | Inputs | Union | Shared misses | All TO | SAT | UNSAT | Unknown |
|---|---:|---:|---:|---:|---:|---:|---:|
| Verification and equivalence | 22 | 4 | 18 |  11 | 2 | 15 | 1 |
| Scheduling and allocation | 16 | 8 | 8 |  6 | 3 | 2 | 3 |

Verification and equivalence includes `algorithm-equivalence-checking`, `equivalence-checking`, `hardware-model-checking`, `hardware-verification`, `hashtable-safety`, `miter`, `multiplier-circuit-miters`, `multiplier-verification`, `risc-instruction-removal-golcrest`, `software-verification`.

Scheduling and allocation includes `profitable-robust-production`, `scheduling`, `school-timetabling`, `set-covering`.

## Families ranked by shared misses

Cumulative share counts inputs missed by all three backends, once per input. The three backend columns are verified solves. S, U and ? split shared misses by their archived status. Families tied on misses are sorted alphabetically.

| Family | Inputs | CaDiCaL | Kissat | AE | Shared misses | S | U | ? | Cumulative |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| hardware-model-checking | 4 | 0 | 0 | 0 | 4 | 1 | 2 | 1 | 5.6% |
| scheduling | 10 | 4 | 5 | 6 | 4 | 2 | 2 | 0 | 11.3% |
| belpyramid-puzzle | 3 | 0 | 0 | 0 | 3 | 1 | 2 | 0 | 15.5% |
| hypertree-decomposition | 3 | 0 | 0 | 0 | 3 | 2 | 1 | 0 | 19.7% |
| miter | 5 | 2 | 2 | 2 | 3 | 1 | 2 | 0 | 23.9% |
| software-verification | 3 | 0 | 0 | 0 | 3 | 0 | 3 | 0 | 28.2% |
| algorithm-equivalence-checking | 2 | 0 | 0 | 0 | 2 | 0 | 2 | 0 | 31.0% |
| hashtable-safety | 2 | 0 | 0 | 0 | 2 | 0 | 2 | 0 | 33.8% |
| profitable-robust-production | 2 | 0 | 0 | 0 | 2 | 1 | 0 | 1 | 36.6% |
| rbsat | 2 | 0 | 0 | 0 | 2 | 2 | 0 | 0 | 39.4% |
| school-timetabling | 2 | 0 | 0 | 0 | 2 | 0 | 0 | 2 | 42.3% |
| trigonometric-functions | 2 | 0 | 0 | 0 | 2 | 0 | 2 | 0 | 45.1% |
| allowable-seqence | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 46.5% |
| antibandwidth | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 47.9% |
| argumentation | 3 | 1 | 1 | 0 | 1 | 0 | 1 | 0 | 49.3% |
| at-least-two-sol | 2 | 1 | 1 | 1 | 1 | 0 | 1 | 0 | 50.7% |
| boxfolding | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 52.1% |
| clique-width | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 53.5% |
| coloring | 2 | 0 | 1 | 0 | 1 | 1 | 0 | 0 | 54.9% |
| cover | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 56.3% |
| cyclic-anti-bandwidth | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 57.7% |
| equivalence-checking | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 59.2% |
| greentao | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 60.6% |
| hardware-verification | 2 | 1 | 1 | 1 | 1 | 0 | 1 | 0 | 62.0% |
| heule-folkman | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 63.4% |
| independent-set | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 64.8% |
| independent-set-reconfiguration | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 66.2% |
| influence-maximization | 2 | 1 | 1 | 0 | 1 | 1 | 0 | 0 | 67.6% |
| ktf | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 69.0% |
| mechanical-master-key | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 70.4% |
| mosoi-289 | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 71.8% |
| multiplier-circuit-miters | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 73.2% |
| ntil | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 74.6% |
| oddball-weighing | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 76.1% |
| petrinet-concurrency | 2 | 1 | 1 | 1 | 1 | 0 | 0 | 1 | 77.5% |
| pigeon-hole | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 78.9% |
| planning | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 80.3% |
| ramsey-numbers | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 81.7% |
| random-circuits | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 83.1% |
| random-csp | 2 | 1 | 0 | 0 | 1 | 1 | 0 | 0 | 84.5% |
| risc-instruction-removal-golcrest | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 85.9% |
| social-golfer | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 87.3% |
| sorting-networks | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 88.7% |
| stedman-triples | 2 | 0 | 0 | 1 | 1 | 1 | 0 | 0 | 90.1% |
| subgraph-isomorphism | 2 | 1 | 1 | 1 | 1 | 0 | 1 | 0 | 91.5% |
| sum-of-3-cubes | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 93.0% |
| tensors | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 94.4% |
| termination-analysis | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 95.8% |
| test-configuration | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 97.2% |
| tournament | 1 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 98.6% |
| tree-decomposition | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 100.0% |
| brent-equations | 2 | 1 | 2 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| cellular-automata | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| clique-coloring | 2 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 100.0% |
| count | 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| graph-coloring | 3 | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 100.0% |
| hamiltonian | 3 | 2 | 3 | 3 | 0 | 0 | 0 | 0 | 100.0% |
| hamiltonian-cycle | 1 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| hgen | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 100.0% |
| interval-matching | 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| lights-out | 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| long-learned-clauses | 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| minimal-superpermutation | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| modcircuits | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 100.0% |
| multiplier-verification | 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| ordering-principle-xor | 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| perfect-matching | 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| purdom-instances | 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| pythagorean-triples | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| relational-dependencies | 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| set-covering | 2 | 2 | 1 | 2 | 0 | 0 | 0 | 0 | 100.0% |
| sliding-puzzle | 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 100.0% |
| stable-semantics | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 100.0% |
| tseitin-formulas | 2 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 100.0% |

## Size rule and memory replays

The [prespecified lookup](SECONDARY.md) selects Kissat for 9 inputs and CaDiCaL for 111. Using the measured 4 GB outcomes would give 41 answers and 9904.00 s PAR-2. These are projections without a new run or selection overhead.

| Compared with | Added | Lost | Net |
|---|---:|---:|---:|
| CaDiCaL | 1 | 0 | +1 |
| Kissat | 6 | 5 | +1 |
| AE | 7 | 6 | +1 |

The separate 12 GB run repeated 22 memory kills on 12 inputs. No additional trial verified an answer. 18 timed out and 4 ran out of memory again. Only memory failures were repeated.

| Family | GBD | Backend | 4 GB | 12 GB result | Solve s | Peak GB |
|---|---|---|---|---|---:|---:|
| hashtable-safety | bc7dc7a8 | ae | OOM | TIMEOUT | - | 7.382 |
| hashtable-safety | bc7dc7a8 | cadical | OOM | TIMEOUT | - | 7.786 |
| hashtable-safety | bc7dc7a8 | kissat | OOM | TIMEOUT | - | 8.219 |
| hashtable-safety | 6e31e88a | ae | OOM | TIMEOUT | - | 8.790 |
| hashtable-safety | 6e31e88a | cadical | OOM | TIMEOUT | - | 8.805 |
| hashtable-safety | 6e31e88a | kissat | OOM | TIMEOUT | - | 9.588 |
| profitable-robust-production | d66ab8bc | cadical | OOM | TIMEOUT | - | 5.115 |
| hypertree-decomposition | 5e933a62 | cadical | OOM | TIMEOUT | - | 4.132 |
| hypertree-decomposition | 6b4f076f | cadical | OOM | TIMEOUT | - | 4.833 |
| hardware-model-checking | e436f630 | cadical | OOM | TIMEOUT | - | 6.575 |
| hardware-model-checking | c2596b3f | ae | OOM | TIMEOUT | - | 4.450 |
| hardware-model-checking | c2596b3f | cadical | OOM | TIMEOUT | - | 8.456 |
| hardware-model-checking | c2596b3f | kissat | OOM | TIMEOUT | - | 4.838 |
| profitable-robust-production | 150b5f8c | ae | OOM | TIMEOUT | - | 5.596 |
| profitable-robust-production | 150b5f8c | cadical | OOM | OOM | - | 12.000 |
| profitable-robust-production | 150b5f8c | kissat | OOM | TIMEOUT | - | 5.275 |
| hardware-model-checking | 3cbd8201 | cadical | OOM | TIMEOUT | - | 4.488 |
| software-verification | c98459d6 | cadical | OOM | TIMEOUT | - | 5.470 |
| miter | e371cd7c | ae | OOM | TIMEOUT | - | 11.036 |
| miter | e371cd7c | cadical | OOM | OOM | - | 12.000 |
| miter | e371cd7c | kissat | OOM | OOM | - | 12.000 |
| coloring | aff1b7e4 | cadical | OOM | OOM | - | 12.000 |

## Individual results

Bold times are verified structural decisions. The status shows the archived label, with the verified answer appended for resolved unknowns. The main table uses the frozen 4 GB budget only.

| Year | Family | GBD | Status | CaDiCaL | Kissat | AE | Structural path |
|---|---|---|---|---:|---:|---:|---|
| 2025 | algorithm-equivalence-checking | 8e1f70e5 | unsat | TO | TO | TO |  |
| 2025 | algorithm-equivalence-checking | d4256f75 | unsat | TO | TO | TO |  |
| 2026 | allowable-seqence | 776ff89b | sat | TO | TO | TO |  |
| 2020 | antibandwidth | 32076b11 | sat | TO | TO | TO |  |
| 2025 | argumentation | 674affb2 | sat | TO | 13.473 | TO |  |
| 2021 | argumentation | 9754fc1a | sat | 14.006 | TO | TO |  |
| 2024 | argumentation | e84b00b1 | unsat | TO | TO | TO |  |
| 2021 | at-least-two-sol | 070fde31 | unsat | 12.543 | 1.632 | 3.515 |  |
| 2021 | at-least-two-sol | cdf559a1 | unsat | TO | TO | TO |  |
| 2025 | belpyramid-puzzle | 27cb3a6c | unsat | TO | TO | TO |  |
| 2025 | belpyramid-puzzle | f37757b2 | sat | TO | TO | TO |  |
| 2025 | belpyramid-puzzle | fdc4dd70 | unsat | TO | TO | TO |  |
| 2026 | boxfolding | da6fae94 | sat | TO | TO | TO |  |
| 2023 | brent-equations | 6e9cae51 | sat | TO | 49.632 | TO |  |
| 2023 | brent-equations | eca36923 | sat | 0.320 | 8.642 | 1.112 |  |
| 2022 | cellular-automata | 02627689 | unsat | TO | TO | 32.600 |  |
| 2025 | clique-coloring | 110f8eb8 | unknown to UNSAT | **0.082** | **0.082** | **0.082** | colour-hall |
| 2025 | clique-coloring | 21415e80 | unknown to UNSAT | **0.149** | **0.147** | **0.148** | colour-hall |
| 2020 | clique-width | 172ecb98 | unsat | TO | TO | TO |  |
| 2020 | coloring | aff1b7e4 | sat | OOM | 31.109 | TO |  |
| 2020 | coloring | cdd13111 | sat | TO | TO | TO |  |
| 2026 | count | fbd9968f | unsat | **0.058** | **0.061** | **0.061** | modular |
| 2020 | cover | 4e6ed029 | unknown | TO | TO | TO |  |
| 2026 | cyclic-anti-bandwidth | 8456155d | sat | TO | TO | TO |  |
| 2025 | equivalence-checking | f626408e | unsat | TO | TO | TO |  |
| 2026 | graph-coloring | 1fac9051 | unsat | **0.019** | **0.018** | **0.019** | clique-hall |
| 2026 | graph-coloring | 7372171e | unsat | **0.040** | **0.040** | **0.041** | clique-hall |
| 2026 | graph-coloring | fbbfbee9 | unsat | **0.020** | **0.021** | **0.020** | clique-hall |
| 2026 | greentao | d4a6b1a2 | unknown | TO | TO | TO |  |
| 2024 | hamiltonian | 57f4ea7a | unsat | TO | 28.033 | 33.017 |  |
| 2025 | hamiltonian | a497d784 | sat | 0.835 | 0.090 | 0.508 |  |
| 2024 | hamiltonian | f296fe70 | unsat | 35.383 | 13.373 | 19.916 |  |
| 2021 | hamiltonian-cycle | d21b6636 | sat | TO | 45.725 | 49.600 |  |
| 2022 | hardware-model-checking | 3cbd8201 | unsat | OOM | TO | TO |  |
| 2022 | hardware-model-checking | 925c82e2 | unknown | TO | TO | TO |  |
| 2022 | hardware-model-checking | c2596b3f | sat | OOM | OOM | OOM |  |
| 2022 | hardware-model-checking | e436f630 | unsat | OOM | TO | TO |  |
| 2026 | hardware-verification | 12cd0c31 | unsat | 11.157 | 4.398 | 4.008 |  |
| 2021 | hardware-verification | 594129eb | unsat | TO | TO | TO |  |
| 2023 | hashtable-safety | 6e31e88a | unsat | OOM | OOM | OOM |  |
| 2023 | hashtable-safety | bc7dc7a8 | unsat | OOM | OOM | OOM |  |
| 2024 | heule-folkman | 461df1a7 | sat | TO | TO | TO |  |
| 2020 | hgen | c4640fb5 | sat | 9.077 | 41.454 | TO |  |
| 2021 | hypertree-decomposition | 5e933a62 | sat | OOM | TO | TO |  |
| 2020 | hypertree-decomposition | 6b4f076f | sat | OOM | TO | TO |  |
| 2024 | hypertree-decomposition | a5fc113e | unsat | TO | TO | TO |  |
| 2024 | independent-set | 2b032f8a | sat | TO | TO | TO |  |
| 2022 | independent-set-reconfiguration | 6901858f | unsat | TO | TO | TO |  |
| 2020 | influence-maximization | f26488d3 | sat | 47.386 | 34.583 | TO |  |
| 2020 | influence-maximization | f32bb347 | sat | TO | TO | TO |  |
| 2023 | interval-matching | b6c6f108 | unsat | **0.057** | **0.054** | **0.050** | component-hall |
| 2021 | ktf | 15ba9eb4 | unknown | TO | TO | TO |  |
| 2026 | lights-out | 0efcbd10 | unsat | **0.011** | **0.013** | **0.010** | graph |
| 2023 | long-learned-clauses | a64f3c1a | unsat | **0.006** | **0.006** | **0.005** | graph |
| 2025 | mechanical-master-key | 5d62e4d7 | unknown | TO | TO | TO |  |
| 2021 | minimal-superpermutation | 5584cc46 | sat | 58.236 | TO | 12.424 |  |
| 2023 | miter | 0811f761 | unsat | TO | TO | TO |  |
| 2020 | miter | 770180d4 | unsat | 29.827 | 13.594 | 14.732 |  |
| 2020 | miter | b7f30726 | unsat | TO | TO | TO |  |
| 2024 | miter | c8e64404 | sat | 8.970 | 10.181 | 21.765 |  |
| 2024 | miter | e371cd7c | sat | OOM | OOM | OOM |  |
| 2023 | modcircuits | 0336f81b | sat | 39.653 | 25.451 | TO |  |
| 2026 | mosoi-289 | f8a3fae2 | unknown | TO | TO | TO |  |
| 2026 | multiplier-circuit-miters | c7449e5b | unsat | TO | TO | TO |  |
| 2025 | multiplier-verification | a7088377 | unsat | 0.619 | 21.105 | 1.752 |  |
| 2026 | ntil | 553b056f | unknown | TO | TO | TO |  |
| 2025 | oddball-weighing | 296fd43e | unsat | TO | TO | TO |  |
| 2025 | ordering-principle-xor | 22c8d6aa | unsat | **0.098** | **0.096** | **0.092** | order |
| 2021 | perfect-matching | 9a296539 | unsat | **0.010** | **0.009** | **0.011** | implied-component |
| 2020 | petrinet-concurrency | 21fc09c6 | unknown | TO | TO | TO |  |
| 2021 | petrinet-concurrency | d2ec1de1 | sat | 5.516 | 2.854 | 5.249 |  |
| 2021 | pigeon-hole | 3aef3d8d | unsat | TO | TO | TO |  |
| 2021 | planning | 1a3320d3 | unsat | TO | TO | TO |  |
| 2023 | profitable-robust-production | 150b5f8c | unknown | OOM | OOM | OOM |  |
| 2023 | profitable-robust-production | d66ab8bc | sat | OOM | TO | TO |  |
| 2025 | purdom-instances | e318e2ac | sat | 23.012 | 12.473 | 21.047 |  |
| 2024 | pythagorean-triples | f561c52b | sat | 1.562 | TO | 31.508 |  |
| 2025 | ramsey-numbers | 99bd0555 | unknown | TO | TO | TO |  |
| 2024 | random-circuits | 71ec94c2 | sat | TO | TO | TO |  |
| 2022 | random-csp | b8e3b884 | sat | 6.253 | TO | TO |  |
| 2020 | random-csp | bd3f31c8 | sat | TO | TO | TO |  |
| 2024 | rbsat | 5e5fe73a | sat | TO | TO | TO |  |
| 2025 | rbsat | a8608545 | sat | TO | TO | TO |  |
| 2021 | relational-dependencies | 9c4892c9 | unsat | 0.440 | 2.281 | 2.533 |  |
| 2023 | risc-instruction-removal-golcrest | 2e808d21 | unsat | TO | TO | TO |  |
| 2025 | scheduling | 081f111a | sat | 0.010 | 0.023 | 0.021 |  |
| 2024 | scheduling | 1afa2d7a | sat | 21.970 | 16.709 | 16.020 |  |
| 2024 | scheduling | 2a15a301 | sat | 22.380 | 16.754 | 33.546 |  |
| 2022 | scheduling | 37202173 | unsat | TO | TO | TO |  |
| 2024 | scheduling | 44c25de7 | sat | TO | TO | TO |  |
| 2024 | scheduling | 74f145bb | sat | TO | TO | TO |  |
| 2024 | scheduling | 7f7109dc | unsat | 0.809 | 0.665 | 1.016 |  |
| 2021 | scheduling | 8226a866 | sat | TO | 25.598 | 44.215 |  |
| 2021 | scheduling | ba5451ca | unsat | TO | TO | TO |  |
| 2020 | scheduling | ba71e5c8 | sat | TO | TO | 40.406 |  |
| 2026 | school-timetabling | 16801769 | unknown | TO | TO | TO |  |
| 2026 | school-timetabling | fa3e27fb | unknown | TO | TO | TO |  |
| 2023 | set-covering | 63159b6b | sat | 1.505 | TO | 48.771 |  |
| 2025 | set-covering | 663bb565 | unsat | 9.690 | 9.174 | 19.445 |  |
| 2021 | sliding-puzzle | 3d8792b5 | sat | **0.050** | **0.050** | **0.052** | planning |
| 2023 | social-golfer | 10196804 | sat | TO | TO | TO |  |
| 2022 | software-verification | 16a0949c | unsat | TO | TO | TO |  |
| 2022 | software-verification | b3cf73d0 | unsat | TO | TO | TO |  |
| 2022 | software-verification | c98459d6 | unsat | OOM | TO | TO |  |
| 2021 | sorting-networks | 74acaa62 | unsat | TO | TO | TO |  |
| 2026 | stable-semantics | 958fd8bd | unsat | 26.878 | CT | TO |  |
| 2020 | stedman-triples | 11f7856b | sat | TO | TO | 13.782 |  |
| 2021 | stedman-triples | d42c9f67 | sat | TO | TO | TO |  |
| 2024 | subgraph-isomorphism | 39fba358 | unsat | TO | TO | TO |  |
| 2024 | subgraph-isomorphism | af750c18 | sat | 4.239 | 3.704 | 3.945 |  |
| 2021 | sum-of-3-cubes | 8d0d8d3b | unknown | TO | TO | TO |  |
| 2022 | tensors | 7a67847b | sat | TO | TO | TO |  |
| 2020 | termination-analysis | d8e3290d | sat | TO | TO | TO |  |
| 2021 | test-configuration | 8ab56bb3 | unsat | TO | TO | TO |  |
| 2025 | tournament | f4ca5fca | sat | TO | TO | TO |  |
| 2021 | tree-decomposition | 82cad197 | unsat | TO | TO | TO |  |
| 2023 | trigonometric-functions | 8fa526d2 | unsat | TO | TO | TO |  |
| 2026 | trigonometric-functions | bd0b055b | unsat | TO | TO | TO |  |
| 2022 | tseitin-formulas | c23aed72 | unsat | **0.008** | **0.008** | **0.006** | graph |
| 2023 | tseitin-formulas | ff5170c6 | unsat | **0.006** | **0.006** | **0.006** | graph |
