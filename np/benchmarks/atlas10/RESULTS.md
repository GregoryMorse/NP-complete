# Atlas 1.0 on held-out Main 2026 instances

The [protocol and source hashes](README.md) cover 80 new inputs across 63 family labels. Each configuration had one run per input. Lower PAR-2 is better. The 60 s solver limit includes dispatch, conversion and proof assembly. Each uncredited run costs 120 s. Checking has a separate 300 s deadline.

| Configuration | SAT | UNSAT | Verified | PAR-2 sum (s) | Check time (s) | Peak (GiB) |
|---|---:|---:|---:|---:|---:|---:|
| CaDiCaL 3.1.0 | 11 | 6 | 17/80 | 7,810.15 | 40.28 | 9.31 |
| Kissat 4.0.4 | 9 | 8 | 17/80 | 7,799.78 | 508.64 | 3.91 |
| AE-Kissat-MAB | 13 | 7 | 20/80 | 7,620.83 | 549.83 | 3.91 |
| Atlas + CaDiCaL | 14 | 10 | 24/80 | 7,029.14 | 45.97 | 9.38 |
| Atlas + CaDiCaL factor | 12 | 9 | 21/80 | 7,399.66 | 42.35 | 9.23 |
| Atlas + AE | 17 | 10 | 27/80 | 6,890.62 | 577.99 | 3.91 |

The peak is the maximum single-job cgroup usage across solving and checking. Check time includes recorded checker timeouts.

## Paired outcomes

Wins and losses count cases solved by exactly one side. A positive saving is a lower PAR-2 sum for the first configuration.

| First | Reference | Wins | Losses | Both | Neither | Saved (s) |
|---|---|---:|---:|---:|---:|---:|
| Atlas + CaDiCaL | CaDiCaL 3.1.0 | 7 | 0 | 17 | 56 | +781.01 |
| Atlas + CaDiCaL factor | Atlas + CaDiCaL | 0 | 3 | 21 | 56 | -370.53 |
| Atlas + AE | AE-Kissat-MAB | 7 | 0 | 20 | 53 | +730.21 |
| Atlas + AE | Atlas + CaDiCaL | 5 | 2 | 22 | 51 | +138.52 |
| Atlas + CaDiCaL | Kissat 4.0.4 | 9 | 2 | 15 | 54 | +770.64 |
| Atlas + AE | Kissat 4.0.4 | 12 | 2 | 15 | 51 | +909.16 |

## Routes and failures

- Atlas + CaDiCaL recorded applied 1, cap 12, front 5, size 36, skip 26. Verified paths were block 1, factored 1, fallback 18, field3 2, hall 2.
- Atlas + CaDiCaL factor recorded applied 1, cap 13, front 5, size 36, skip 25. Verified paths were block 1, factored 1, fallback 15, field3 2, hall 2.
- Atlas + AE recorded applied 1, cap 12, front 5, size 36, skip 26. Verified paths were block 1, factored 1, fallback 21, field3 2, hall 2.

- CaDiCaL 3.1.0 recorded TIMEOUT 63.
- Kissat 4.0.4 recorded CHECK_TIMEOUT 1, TIMEOUT 62.
- AE-Kissat-MAB recorded CHECK_TIMEOUT 1, TIMEOUT 59.
- Atlas + CaDiCaL recorded TIMEOUT 56.
- Atlas + CaDiCaL factor recorded TIMEOUT 59.
- Atlas + AE recorded CHECK_TIMEOUT 1, TIMEOUT 52.

## All 80 instances

Cells give solve seconds, TO for solver timeout, CT for checker timeout or the recorded failure. Bold times identify direct frontend answers or completed certified rewrites. A, F and E use the Atlas frontend with plain CaDiCaL, factored CaDiCaL or AE fallback. Every applied rewrite goes to plain CaDiCaL.

| Family | GBD | Truth | CaDiCaL | Kissat | AE | A | F | E |
|---|---|---|---:|---:|---:|---:|---:|---:|
| 2d-strip-packing | `ae48df65` | UNSAT | TO | 44.23 | TO | TO | TO | TO |
| algebra | `a42230be` | SAT | TO | TO | TO | TO | TO | TO |
| algorithm-equivalence-checking | `824cd6f3` | UNSAT | TO | TO | TO | TO | TO | TO |
| allowable-seqence | `3b0eeddc` | SAT | TO | TO | TO | TO | TO | TO |
| allowable-seqence | `6f1b15eb` | SAT | TO | TO | TO | TO | TO | TO |
| argumentation | `80bb5209` | SAT | 8.22 | 2.66 | 2.45 | 9.01 | 9.33 | 3.61 |
| argumentation | `e67d733d` | SAT | 34.94 | TO | TO | 35.46 | 25.82 | TO |
| baseball-lineup | `180e6d8b` | SAT | TO | TO | TO | TO | TO | TO |
| baseball-lineup | `b54b26f3` | SAT | TO | TO | TO | TO | TO | TO |
| bitvector | `cc436db9` | UNSAT | TO | TO | TO | TO | TO | TO |
| boxfolding | `147ae051` | SAT | TO | TO | TO | TO | TO | TO |
| boxfolding | `2563ea83` | SAT | TO | TO | TO | TO | TO | TO |
| cardinality-constraints | `166e1e5a` | UNSAT | TO | TO | TO | TO | TO | TO |
| cardinality-constraints | `b023ea0e` | UNSAT | TO | 35.72 | TO | 56.97 | TO | 55.96 |
| cellular-automata | `6e297bdb` | UNSAT | 32.67 | TO | 39.30 | 32.19 | 40.65 | 38.88 |
| chnl | `2027301e` | UNSAT | TO | TO | TO | TO | TO | TO |
| chnl | `bcdc8948` | UNSAT | TO | TO | TO | TO | TO | TO |
| circuit-equivalence-checking | `fbf3b9f8` | UNSAT | TO | TO | TO | TO | TO | TO |
| clique-coloring | `5d06225b` | UNSAT | TO | TO | TO | TO | TO | TO |
| clique-formulas | `cb2e8b7f` | UNSAT | TO | 7.89 | 17.88 | **0.128** block | **0.123** block | **0.129** block |
| coloring | `83ced7d9` | SAT | TO | TO | TO | TO | TO | TO |
| count | `fbd9968f` | UNSAT | TO | TO | TO | TO | TO | TO |
| crafted-cec | `8390dca2` | SAT | TO | 15.30 | TO | TO | TO | TO |
| cril-misc | `59b585a3` | UNSAT | TO | TO | TO | TO | TO | TO |
| cyclic-anti-bandwidth | `31fa0036` | SAT | TO | TO | TO | TO | TO | TO |
| datapath-equivalence-checking | `27495ba0` | UNSAT | TO | TO | TO | TO | TO | TO |
| datapath-equivalence-checking | `2a38c5d4` | UNSAT | TO | TO | TO | TO | TO | TO |
| diagnosis | `1f81f7e0` | SAT | TO | TO | TO | TO | TO | TO |
| edge-matching | `fca71c20` | SAT | 12.18 | TO | TO | 12.24 | 46.85 | TO |
| ensemble-computation | `5cae5c06` | SAT | TO | TO | TO | TO | TO | TO |
| exam-scheduling | `92b22042` | UNSAT | TO | TO | TO | TO | TO | TO |
| fpga-routing | `3c4ac805` | UNSAT | TO | TO | TO | **0.009** hall | **0.009** hall | **0.009** hall |
| generic-csp | `d0b5d1dc` | UNSAT | 37.76 | 24.62 | 35.38 | 38.96 | 57.43 | 35.31 |
| graph-coloring | `6ddda968` | UNSAT | TO | TO | TO | TO | TO | TO |
| gray_codes | `c261941b` | UNSAT | TO | TO | TO | TO | TO | TO |
| grs-fp-comm | `40ae60a6` | UNSAT | TO | TO | TO | TO | TO | TO |
| hamiltonian | `4ae685a1` | SAT | 15.36 | TO | TO | 15.20 | TO | 59.66 |
| hamiltonian | `7d311f62` | SAT | TO | TO | 26.84 | TO | TO | 26.79 |
| hardware-verification | `12cd0c31` | UNSAT | 12.35 | 4.32 | 3.78 | 12.42 | 13.87 | 4.07 |
| influence-maximization | `3005623c` | UNSAT | TO | TO | TO | TO | TO | TO |
| knights-problem | `4551c996` | SAT | TO | TO | TO | TO | TO | TO |
| lights-out | `65ee6b49` | SAT | TO | TO | TO | **0.011** factored | **0.011** factored | **0.011** factored |
| linear-equations | `2d89fda1` | SAT | TO | TO | TO | **0.026** field3 | **0.029** field3 | **0.028** field3 |
| linear-equations | `8e1cdc28` | SAT | TO | TO | TO | **0.028** field3 | **0.029** field3 | **0.031** field3 |
| miter | `9d20bb1b` | SAT | 0.540 | 0.258 | 0.247 | 0.691 | 0.800 | 0.416 |
| multiplier-circuit-miters | `5f81a947` | UNSAT | TO | TO | TO | TO | TO | TO |
| multiplier-circuit-miters | `8e5da99e` | UNSAT | TO | TO | TO | TO | TO | TO |
| multiplier-equivalence-checking | `fac2035b` | UNSAT | TO | TO | TO | TO | TO | TO |
| ntil | `75b23436` | SAT | TO | TO | TO | TO | TO | TO |
| ntil | `fed1f1b5` | SAT | TO | TO | TO | TO | TO | TO |
| oddball-weighing | `2c458ef3` | SAT | TO | TO | TO | TO | TO | TO |
| p-center | `011984fd` | UNSAT | 0.010 | 0.006 | 0.006 | 0.037 | 0.035 | 0.035 |
| p-center | `dd5d530a` | UNSAT | 0.015 | 0.008 | 0.007 | 0.060 | 0.061 | 0.041 |
| planning | `09637d3b` | SAT | 14.84 | 4.78 | 13.60 | 15.47 | 30.15 | 13.67 |
| polynomial-multiplication | `3e44926d` | UNSAT | TO | TO | TO | TO | TO | TO |
| quantum-kochen-specker | `6add7e41` | UNSAT | TO | TO | TO | TO | TO | TO |
| quasigroup-completion | `543e67dd` | SAT | TO | TO | 36.37 | TO | TO | 45.05 |
| random-graph-xorsat | `75429ff7` | SAT | TO | TO | TO | TO | TO | TO |
| rbsat | `3ed56242` | SAT | TO | TO | 13.46 | TO | TO | 12.82 |
| scheduling | `37202173` | UNSAT | TO | TO | TO | TO | TO | TO |
| scheduling | `ac625665` | SAT | 35.49 | 37.66 | 47.83 | 34.35 | 53.50 | 47.75 |
| school-timetabling | `f52a3496` | SAT | 8.77 | 11.76 | 17.96 | 8.85 | 8.71 | 18.35 |
| set-covering | `920bbe55` | UNSAT | 30.09 | 25.10 | 36.00 | 29.72 | 27.95 | 34.95 |
| social-golfer | `337ee3de` | UNSAT | TO | TO | TO | TO | TO | TO |
| software-verification | `5220b0e0` | UNSAT | TO | TO | TO | TO | TO | TO |
| software-verification | `878bcc11` | UNSAT | TO | CT | CT | TO | TO | CT |
| sorting-networks | `626c3685` | SAT | TO | TO | TO | TO | TO | TO |
| stable-semantics | `5de866bc` | SAT | 0.967 | 1.47 | 1.14 | 1.31 | 0.758 | 1.49 |
| station-repacking | `510df610` | SAT | TO | TO | 58.09 | TO | TO | 57.75 |
| station-repacking | `5ce7d137` | SAT | TO | TO | 50.43 | TO | TO | 49.47 |
| stedman-triples | `91e0db01` | SAT | TO | TO | TO | TO | TO | TO |
| subgraph-isomorphism | `3598c101` | UNSAT | TO | TO | TO | TO | TO | TO |
| subgraph-isomorphism | `5f65b4cc` | UNSAT | TO | TO | TO | TO | TO | TO |
| subsumptiontest | `0c9da400` | SAT | 4.01 | 22.90 | 18.75 | 4.04 | 3.52 | 22.81 |
| sudoku | `7fe153ce` | UNSAT | TO | TO | TO | TO | TO | TO |
| sudoku-php | `43d40ced` | UNSAT | TO | TO | TO | **0.012** hall | **0.010** hall | **0.011** hall |
| sum-of-3-cubes | `9ef9243f` | SAT | 1.93 | 1.10 | 1.30 | 1.94 | TO | 1.53 |
| termination-analysis | `0cab9100` | UNSAT | TO | TO | TO | TO | TO | TO |
| xor-shifting | `ad5b80bb` | SAT | TO | TO | TO | TO | TO | TO |
| xor-shifting | `d10b8bcd` | SAT | TO | TO | TO | TO | TO | TO |

[Selection](selection.json) · [Frozen source and binary digests](freeze.json) · [Input hashes 0](inputs0.json) · [Input hashes 1](inputs1.json) · [Trials 0](results10-0.json) · [Trials 1](results10-1.json)
