# Atlas 3.6 development measurements

Retrospective samples from [study 43](../atlas43/RESULTS.md). See [methods and limits](README.md) for the selection rules.

## Verification and equivalence

The first 11 had three timeouts in study 43. The last four had at least one verified solution. Status comes from that audit. Free inputs include undriven wires and feedback cuts. Times cover census and probe construction, excluding SAT calls.

| GBD | Family | Control | Status | Free | AND | MUX | MAJ | XOR | Depth | Feedback | ms |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8e1f70e5 | algorithm-equivalence-checking | - | UNSAT | 2835 | 1035 | 176 | 0 | 48 | 32 | 552 | 22.1 |
| d4256f75 | algorithm-equivalence-checking | - | UNSAT | 1709 | 883 | 132 | 0 | 36 | 30 | 414 | 15.0 |
| f626408e | equivalence-checking | - | UNSAT | 40671 | 379603 | 194 | 0 | 67979 | 170 | 2 | 2047.7 |
| 925c82e2 | hardware-model-checking | - | UNKNOWN | 86039 | 19389 | 29917 | 1 | 0 | 36 | 9 | 428.0 |
| 594129eb | hardware-verification | - | UNSAT | 55720 | 88938 | 7003 | 0 | 0 | 142 | 0 | 816.4 |
| 0811f761 | miter | - | UNSAT | 52 | 3672 | 0 | 0 | 0 | 113 | 0 | 17.7 |
| b7f30726 | miter | - | UNSAT | 2900 | 168658 | 0 | 0 | 0 | 1 | 0 | 529.3 |
| c7449e5b | multiplier-circuit-miters | - | UNSAT | 32 | 2080 | 0 | 0 | 813 | 56 | 0 | 15.3 |
| 2e808d21 | risc-instruction-removal-golcrest | - | UNSAT | 157 | 784050 | 67239 | 0 | 1374 | 69484 | 0 | 2968.9 |
| 16a0949c | software-verification | - | UNSAT | 305253 | 229069 | 84225 | 16511 | 2597283 | 167 | 112 | 25532.9 |
| b3cf73d0 | software-verification | - | UNSAT | 413192 | 277964 | 71467 | 9402 | 1335923 | 2012 | 670 | 14696.8 |
| 12cd0c31 | hardware-verification | yes | UNSAT | 2483 | 2246 | 360 | 0 | 0 | 16 | 1 | 38.9 |
| 770180d4 | miter | yes | UNSAT | 756 | 67300 | 0 | 0 | 0 | 1 | 0 | 256.6 |
| c8e64404 | miter | yes | SAT | 843617 | 3225601 | 0 | 0 | 0 | 9 | 25 | 12290.3 |
| a7088377 | multiplier-verification | yes | UNSAT | 58 | 2265 | 79290 | 0 | 3 | 1567 | 0 | 644.0 |

### Simulation

Count nonconstant signature classes up to complementation. Repeat counts wires in nonsingleton classes. Max is the largest such class. Extra counts candidate links after structural grouping. Balanced is a subset of Extra. Constants are separate. The full size histograms are in [study.json](study.json).

#### 256 patterns

| GBD | Outputs | Structural duplicates | Constants | Classes | Singletons | Repeat | Max | Extra | Balanced |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8e1f70e5 | 1259 | 0 | 23 | 1132 | 1032 | 204 | 3 | 104 | 61 |
| d4256f75 | 1051 | 0 | 1 | 981 | 914 | 136 | 3 | 69 | 51 |
| f626408e | 447776 | 56038 | 34988 | 239960 | 164558 | 248230 | 187 | 120022 | 42764 |
| 925c82e2 | 49307 | 25 | 327 | 48820 | 48723 | 257 | 9 | 140 | 30 |
| 594129eb | 95941 | 1 | 39012 | 43262 | 40761 | 16168 | 775 | 13666 | 1504 |
| 0811f761 | 3672 | 0 | 25 | 3577 | 3514 | 133 | 4 | 70 | 29 |
| b7f30726 | 168658 | 72679 | 0 | 95979 | 23300 | 145358 | 2 | 0 | 0 |
| c7449e5b | 2893 | 0 | 6 | 2872 | 2859 | 28 | 3 | 15 | 7 |
| 2e808d21 | 852663 | 0 | 534369 | 49880 | 26785 | 291509 | 2886 | 268414 | 199158 |
| 16a0949c | 2927088 | 39807 | 109046 | 2527953 | 2467168 | 350874 | 324 | 256654 | 188377 |
| b3cf73d0 | 1694756 | 43764 | 105776 | 1328980 | 1302509 | 286471 | 4059 | 226657 | 160651 |
| 12cd0c31 | 2606 | 0 | 495 | 1910 | 1804 | 307 | 11 | 201 | 0 |
| 770180d4 | 67300 | 33650 | 40 | 33630 | 0 | 67260 | 2 | 0 | 0 |
| c8e64404 | 3225601 | 1600 | 0 | 3224001 | 3222401 | 3200 | 2 | 0 | 0 |
| a7088377 | 81558 | 0 | 81173 | 199 | 140 | 245 | 34 | 186 | 6 |

#### 512 patterns

| GBD | Outputs | Structural duplicates | Constants | Classes | Singletons | Repeat | Max | Extra | Balanced |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8e1f70e5 | 1259 | 0 | 7 | 1175 | 1100 | 152 | 3 | 77 | 49 |
| d4256f75 | 1051 | 0 | 0 | 996 | 943 | 108 | 3 | 55 | 44 |
| f626408e | 447776 | 56038 | 24946 | 261525 | 180141 | 242689 | 120 | 107315 | 39719 |
| 925c82e2 | 49307 | 25 | 263 | 48961 | 48897 | 147 | 4 | 59 | 19 |
| 594129eb | 95941 | 1 | 36630 | 48141 | 45623 | 13688 | 595 | 11169 | 1489 |
| 0811f761 | 3672 | 0 | 19 | 3593 | 3538 | 115 | 3 | 60 | 26 |
| b7f30726 | 168658 | 72679 | 0 | 95979 | 23300 | 145358 | 2 | 0 | 0 |
| c7449e5b | 2893 | 0 | 5 | 2878 | 2868 | 20 | 2 | 10 | 6 |
| 2e808d21 | 852663 | 0 | 529805 | 54202 | 29971 | 292887 | 2121 | 268656 | 197420 |
| 16a0949c | 2927088 | 39807 | 73730 | 2583639 | 2525534 | 327824 | 324 | 235721 | 184221 |
| b3cf73d0 | 1694756 | 43764 | 72103 | 1381761 | 1355014 | 267639 | 4058 | 207079 | 158731 |
| 12cd0c31 | 2606 | 0 | 318 | 2173 | 2096 | 192 | 6 | 115 | 0 |
| 770180d4 | 67300 | 33650 | 40 | 33630 | 0 | 67260 | 2 | 0 | 0 |
| c8e64404 | 3225601 | 1600 | 0 | 3224001 | 3222401 | 3200 | 2 | 0 | 0 |
| a7088377 | 81558 | 0 | 80973 | 208 | 143 | 442 | 200 | 377 | 6 |

### Candidate checks

Local counts are LRAT-verified identities / probes in six-level cones. Original counts are pairs with both implications replayed by unit propagation on the raw formula / probes, including local differences. A dash means no probes in a stratum. The original check was limited to three million clauses.

| GBD | Local balanced | Local skew | Original balanced | Original skew |
|---|---:|---:|---:|---:|
| 8e1f70e5 | 34/49 | 2/28 | 36/49 | 5/28 |
| d4256f75 | 35/44 | 1/11 | 36/44 | 2/11 |
| f626408e | 21/64 | 13/64 | 6/64 | 14/64 |
| 925c82e2 | 1/19 | 4/40 | 1/19 | 11/40 |
| 594129eb | 20/64 | 5/64 | 13/64 | 9/64 |
| 0811f761 | 5/26 | 13/34 | 5/26 | 12/34 |
| b7f30726 | - | - | - | - |
| c7449e5b | 0/6 | 0/4 | 0/6 | 0/4 |
| 2e808d21 | 0/64 | 0/64 | 0/64 | 0/64 |
| 16a0949c | 0/64 | 0/64 | - | - |
| b3cf73d0 | 0/64 | 0/64 | - | - |
| 12cd0c31 | - | 2/64 | - | 0/64 |
| 770180d4 | - | - | - | - |
| c8e64404 | - | - | - | - |
| a7088377 | 6/6 | 3/64 | 3/6 | 10/64 |

### Arithmetic cuts

Pairs count distinct sum and carry outputs per shared support. Coverage counts distinct paired sum outputs / all sum outputs. Cuts may overlap. Caps counts outputs where the cut search reached its limit.

| GBD | HA pairs | HA supports | 2-input coverage | FA pairs | FA supports | 3-input coverage | Caps | MAJ skips |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 8e1f70e5 | 0 | 0 | 0/48 | 0 | 0 | - | 0 | 0 |
| d4256f75 | 0 | 0 | 0/36 | 0 | 0 | - | 0 | 0 |
| f626408e | 6518 | 3371 | 3762/68358 | 68 | 37 | 46/8571 | 0 | 0 |
| 925c82e2 | 0 | 0 | - | 0 | 0 | - | 0 | 0 |
| 594129eb | 3 | 1 | 1/1 | 0 | 0 | - | 0 | 0 |
| 0811f761 | 1576 | 620 | 620/620 | 283 | 283 | 283/537 | 0 | 0 |
| b7f30726 | 0 | 0 | - | 0 | 0 | - | 0 | 0 |
| c7449e5b | 665 | 467 | 467/813 | 287 | 287 | 287/552 | 0 | 0 |
| 2e808d21 | 32871 | 16558 | 16558/17655 | 5930 | 5930 | 5930/12935 | 13 | 0 |
| 16a0949c | 87442 | 20220 | 20734/2597283 | 83 | 42 | 42/259755 | 3957 | 45 |
| b3cf73d0 | 790403 | 86883 | 88249/1335923 | 0 | 0 | 0/217109 | 49639 | 0 |
| 12cd0c31 | 0 | 0 | - | 0 | 0 | - | 0 | 0 |
| 770180d4 | 0 | 0 | - | 0 | 0 | - | 0 | 0 |
| c8e64404 | 691814 | 345907 | 345907/345907 | 0 | 0 | - | 0 | 0 |
| a7088377 | 4 | 1 | 1/3 | 0 | 0 | - | 0 | 0 |

## Restored Hall

Median solve 4.55 ms, median LRAT replay 11.10 ms.

| GBD | Solve ms | Check ms | RUP | RAT | Pure | Bytes |
|---|---:|---:|---:|---:|---:|---:|
| 3aef3d8d | 5.869 | 11.095 | 1662 | 2806 | 1728 | 221531 |
| 3aef3d8d | 4.554 | 11.337 | 1662 | 2806 | 1728 | 221531 |
| 3aef3d8d | 4.529 | 10.932 | 1662 | 2806 | 1728 | 221531 |

## SAT backend disagreements, 15 inputs and three seeds

Each verified model counts once per input and seed. Wins and losses are paired against default. PAR-2 charges 120 s for either failure. Checking is separate. The two samples have different selection rules and seed counts.

| CaDiCaL | SAT | Wins | Losses | Timeout | OOM | PAR-2 s | Check s |
|---|---:|---:|---:|---:|---:|---:|---:|
| default | 23 | 0 | 0 | 19 | 3 | 3107.91 | 15.07 |
| target0 | 19 | 4 | 8 | 23 | 3 | 3397.26 | 35.40 |
| target2 | 27 | 9 | 5 | 15 | 3 | 2786.23 | 40.56 |
| rephase0 | 8 | 3 | 18 | 34 | 3 | 4689.56 | 24.03 |
| rephase2 | 23 | 6 | 6 | 19 | 3 | 3082.34 | 16.60 |
| no-walk | 8 | 5 | 20 | 34 | 3 | 4702.88 | 26.76 |
| no-lucky | 25 | 7 | 5 | 17 | 3 | 3003.36 | 16.11 |

Each cell lists results by ascending seed. **S** means verified SAT, **T** timeout and **M** memory limit.

| GBD | Family | default | target0 | target2 | rephase0 | rephase2 | no-walk | no-lucky |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 674affb2 | argumentation | TTS | SSS | SSS | STS | TTS | STS | STT |
| 9754fc1a | argumentation | SST | TTT | TTT | TTT | STT | TTT | STT |
| 6e9cae51 | brent-equations | TTT | TTT | SSS | TTT | STT | STT | STS |
| aff1b7e4 | coloring | MMM | MMM | MMM | MMM | MMM | MMM | MMM |
| d21b6636 | hamiltonian-cycle | TTT | TTT | TTT | TTT | TTT | TTT | TTT |
| c4640fb5 | hgen | SSS | SSS | SSS | TTT | SSS | TTT | SSS |
| f26488d3 | influence-maximization | TSS | STT | TSS | TTT | SSS | TTT | SSS |
| 5584cc46 | minimal-superpermutation | STT | STT | TSS | STT | SST | TST | TTS |
| 0336f81b | modcircuits | STS | TSS | SSS | SSS | TST | SST | SSS |
| f561c52b | pythagorean-triples | SSS | SSS | SSS | TTT | SSS | TTT | SSS |
| b8e3b884 | random-csp | SSS | SSS | SSS | TTT | SSS | TTT | SSS |
| 8226a866 | scheduling | TST | TTT | SST | TTS | STS | SST | SST |
| ba71e5c8 | scheduling | TST | TTT | TTT | TTT | TTT | TTT | TTT |
| 63159b6b | set-covering | SSS | SSS | SSS | TTS | SSS | TTT | SSS |
| 11f7856b | stedman-triples | TST | TTT | TTT | TTT | TTT | TTT | TTT |

## Follow-up on 35 other SAT inputs and two seeds

Each verified model counts once per input and seed. Wins and losses are paired against default. PAR-2 charges 120 s for either failure. Checking is separate. The two samples have different selection rules and seed counts.

| CaDiCaL | SAT | Wins | Losses | Timeout | OOM | PAR-2 s | Check s |
|---|---:|---:|---:|---:|---:|---:|---:|
| default | 17 | 0 | 0 | 43 | 10 | 6540.35 | 48.40 |
| target2 | 21 | 4 | 0 | 39 | 10 | 6188.19 | 51.13 |

Each cell lists results by ascending seed. **S** means verified SAT, **T** timeout and **M** memory limit.

| GBD | Family | default | target2 |
|---|---:|---:|---:|
| 776ff89b | allowable-seqence | TT | TT |
| 32076b11 | antibandwidth | TT | TT |
| f37757b2 | belpyramid-puzzle | TT | TT |
| da6fae94 | boxfolding | TT | TT |
| eca36923 | brent-equations | SS | SS |
| cdd13111 | coloring | TT | TT |
| 8456155d | cyclic-anti-bandwidth | TT | TT |
| a497d784 | hamiltonian | SS | SS |
| c2596b3f | hardware-model-checking | MM | MM |
| 461df1a7 | heule-folkman | TT | TT |
| 5e933a62 | hypertree-decomposition | MM | MM |
| 6b4f076f | hypertree-decomposition | MM | MM |
| 2b032f8a | independent-set | TT | TT |
| f32bb347 | influence-maximization | TT | TS |
| c8e64404 | miter | SS | SS |
| e371cd7c | miter | MM | MM |
| d2ec1de1 | petrinet-concurrency | SS | SS |
| d66ab8bc | profitable-robust-production | MM | MM |
| e318e2ac | purdom-instances | SS | SS |
| 71ec94c2 | random-circuits | TT | TT |
| bd3f31c8 | random-csp | TT | TT |
| 5e5fe73a | rbsat | TT | TS |
| a8608545 | rbsat | TT | TT |
| 081f111a | scheduling | SS | SS |
| 1afa2d7a | scheduling | SS | SS |
| 2a15a301 | scheduling | ST | SS |
| 44c25de7 | scheduling | TT | TT |
| 74f145bb | scheduling | TT | TT |
| 3d8792b5 | sliding-puzzle | TT | TT |
| 10196804 | social-golfer | TT | ST |
| d42c9f67 | stedman-triples | TT | TT |
| af750c18 | subgraph-isomorphism | SS | SS |
| 7a67847b | tensors | TT | TT |
| d8e3290d | termination-analysis | TT | TT |
| f4ca5fca | tournament | TT | TT |

## Common seeds across all 50 SAT inputs

These rows reuse the two experiments above. Distinct counts a formula once if either seed solved it. Target 2 was selected after the first experiment.

| Seeds | Arm | Trials | SAT | Wins | Losses | Distinct | PAR-2 s |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | default | 50 | 16 | 0 | 0 | 16 | 4305.09 |
| 0 | target2 | 50 | 18 | 4 | 2 | 18 | 4151.90 |
| 1 | default | 50 | 17 | 0 | 0 | 17 | 4278.66 |
| 1 | target2 | 50 | 21 | 7 | 3 | 21 | 3941.51 |
| 0,1 | default | 100 | 33 | 0 | 0 | 20 | 8583.76 |
| 0,1 | target2 | 100 | 39 | 11 | 5 | 22 | 8093.41 |
