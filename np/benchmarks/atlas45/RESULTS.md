# Study 45 results

See [interpretation and reproduction](README.md). All inputs come from [study 43](../atlas43/RESULTS.md).

## Wire projection

Each projection includes a timed CaDiCaL fallback. Setup includes discovery, proof output and rewriting. Later counts accepted merges after pass one. Split counts merges requiring a case split. Rows gives the backend clause count, including the original input on a skip.

| GBD | Mode | Setup ms | Merges | Structural | Split | Later | RUP steps | Rows | Fuel cap |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8e1f70e5 | rup | 26.48 | 41 | 0 | 0 | 0 | 315 | 19242 | 0 |
| 8e1f70e5 | full | 28.39 | 41 | 0 | 0 | 0 | 318 | 19242 | 0 |
| d4256f75 | rup | 19.34 | 38 | 0 | 0 | 0 | 279 | 12254 | 0 |
| d4256f75 | full | 19.52 | 38 | 0 | 0 | 0 | 280 | 12254 | 0 |
| f626408e | rup | 3554.56 | 63138 | 60258 | 0 | 0 | 519138 | 1549541 | 0 |
| f626408e | full | 4275.06 | 67772 | 64055 | 4268 | 0 | 568218 | 1549033 | 0 |
| 594129eb | rup | 1990.57 | 4 | 0 | 0 | 0 | 124 | 2465731 | 1 |
| 594129eb | full | 2011.54 | 1 | 0 | 0 | 0 | 11 | 2465731 | 1 |
| b7f30726 | rup | 741.91 | 2038 | 2038 | 0 | 0 | 12229 | 684664 | 1 |
| b7f30726 | full | 727.80 | 2038 | 2038 | 0 | 0 | 12229 | 684664 | 1 |
| c7449e5b | rup | 14.29 | 0 | 0 | 0 | 0 | 9 | 9495 | 0 |
| c7449e5b | full | 15.31 | 0 | 0 | 0 | 0 | 17 | 9495 | 0 |
| 0811f761 | rup | 17.03 | 20 | 0 | 0 | 0 | 190 | 11048 | 0 |
| 0811f761 | full | 20.57 | 40 | 0 | 20 | 0 | 505 | 11028 | 0 |

### Timed outcomes

One seed, 60 seconds and 4 GB each. The two stock arms use unmodified binaries.

| GBD | cadical | kissat | rup | full |
|---|---:|---:|---:|---:|
| 8e1f70e5 | TIMEOUT | TIMEOUT | TIMEOUT | TIMEOUT |
| d4256f75 | TIMEOUT | TIMEOUT | TIMEOUT | TIMEOUT |
| f626408e | TIMEOUT | TIMEOUT | TIMEOUT | TIMEOUT |
| 594129eb | TIMEOUT | TIMEOUT | TIMEOUT | TIMEOUT |
| b7f30726 | TIMEOUT | TIMEOUT | TIMEOUT | TIMEOUT |
| c7449e5b | TIMEOUT | TIMEOUT | TIMEOUT | TIMEOUT |
| 0811f761 | TIMEOUT | TIMEOUT | TIMEOUT | TIMEOUT |

### Separate instrumented Kissat run

Events count signed merges reported by each instrumented pass. Overlap counts the full prototype's links implied by the signed transitive closure of those events. The two overlap columns can intersect. Joint closure can also connect through both passes.

| GBD | Sweep events | Congruence events | Full links | Sweep overlap | Congruence overlap | Joint overlap | Outside joint |
|---|---:|---:|---:|---:|---:|---:|---:|
| 8e1f70e5 | 125 | 275 | 41 | 33 | 0 | 36 | 5 |
| d4256f75 | 125 | 256 | 38 | 33 | 0 | 36 | 2 |
| f626408e | 344 | 58848 | 67772 | 339 | 54658 | 55059 | 12713 |
| 594129eb | 40 | 635 | 1 | 0 | 0 | 0 | 1 |
| b7f30726 | 0 | 73323 | 2038 | 0 | 2038 | 2038 | 0 |
| c7449e5b | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| 0811f761 | 20 | 245 | 40 | 12 | 1 | 13 | 27 |

## Column normalization

HA and FA count verified signed pairs, one per sum output and arity. Links count adjacent cells classified by the number of input bits in their joint column. RAT and RUP refer to prefix replay on the original instance.

| GBD | HA | FA | 3 bits | 4 bits | 5 bits | Bit identities | RAT | RUP | Prefix bytes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| c7449e5b | 467 | 287 | 116 | 169 | 158 | 2721 | 36416 | 161878 | 10435272 |
| 0811f761 | 620 | 283 | 177 | 448 | 16 | 3552 | 39780 | 169696 | 10062461 |

Both separate disagreement challenges verified. Below are the original problem trials, including construction and any proof joining in the solve budget.

| GBD | Mode | Setup s | Added clauses | Common reference groups | Result |
|---|---:|---:|---:|---:|---:|
| c7449e5b | tables | 1.386 | 13913 | 0 | TIMEOUT |
| c7449e5b | canonical | 1.312 | 41858 | 0 | TIMEOUT |
| 0811f761 | canonical | 1.440 | 46884 | 0 | TIMEOUT |
| 0811f761 | tables | 1.522 | 16676 | 0 | TIMEOUT |

## CaDiCaL 3.1.0 on the 57 known UNSAT inputs

Wins and losses pair the same input and seed against default. PAR-2 counts 120 seconds for failures. Independent replay time is separate.

| Seeds | Mode | Verified | Wins | Losses | Timeout | OOM | PAR-2 s | Check s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | default | 9 | 0 | 0 | 43 | 5 | 5887.91 | 15.63 |
| 0 | target2 | 9 | 1 | 1 | 43 | 5 | 5952.75 | 32.77 |
| 1 | default | 10 | 0 | 0 | 42 | 5 | 5820.47 | 29.99 |
| 1 | target2 | 9 | 1 | 2 | 43 | 5 | 5942.83 | 20.62 |
| 0,1 | default | 19 | 0 | 0 | 85 | 10 | 11708.38 | 45.61 |
| 0,1 | target2 | 18 | 2 | 3 | 86 | 10 | 11895.57 | 53.38 |

Per-trial cells give verified solve seconds, timeout (TO) or memory exhaustion (OOM).

| GBD | Family | Default 0 | Target 2, seed 0 | Default 1 | Target 2, seed 1 |
|---|---:|---:|---:|---:|---:|
| 8e1f70e5 | algorithm-equivalence-checking | TO | TO | TO | TO |
| d4256f75 | algorithm-equivalence-checking | TO | TO | TO | TO |
| e84b00b1 | argumentation | TO | TO | TO | TO |
| 070fde31 | at-least-two-sol | 14.362 | TO | 16.294 | TO |
| cdf559a1 | at-least-two-sol | TO | TO | TO | TO |
| fdc4dd70 | belpyramid-puzzle | TO | TO | TO | TO |
| 27cb3a6c | belpyramid-puzzle | TO | TO | TO | TO |
| 02627689 | cellular-automata | TO | TO | TO | 54.368 |
| 110f8eb8 | clique-coloring | TO | TO | TO | TO |
| 21415e80 | clique-coloring | TO | TO | TO | TO |
| 172ecb98 | clique-width | TO | TO | TO | TO |
| fbd9968f | count | TO | TO | TO | TO |
| f626408e | equivalence-checking | TO | TO | TO | TO |
| fbbfbee9 | graph-coloring | TO | TO | TO | TO |
| 7372171e | graph-coloring | TO | TO | TO | TO |
| 1fac9051 | graph-coloring | TO | TO | TO | TO |
| 57f4ea7a | hamiltonian | TO | TO | TO | TO |
| f296fe70 | hamiltonian | 34.202 | 30.531 | 40.126 | 31.600 |
| e436f630 | hardware-model-checking | OOM | OOM | OOM | OOM |
| 3cbd8201 | hardware-model-checking | OOM | OOM | OOM | OOM |
| 594129eb | hardware-verification | TO | TO | TO | TO |
| 12cd0c31 | hardware-verification | 12.129 | 25.274 | 7.902 | 19.873 |
| bc7dc7a8 | hashtable-safety | OOM | OOM | OOM | OOM |
| 6e31e88a | hashtable-safety | OOM | OOM | OOM | OOM |
| a5fc113e | hypertree-decomposition | TO | TO | TO | TO |
| 6901858f | independent-set-reconfiguration | TO | TO | TO | TO |
| b6c6f108 | interval-matching | TO | TO | TO | TO |
| 0efcbd10 | lights-out | TO | TO | TO | TO |
| a64f3c1a | long-learned-clauses | TO | TO | TO | TO |
| b7f30726 | miter | TO | TO | TO | TO |
| 770180d4 | miter | 29.045 | 30.178 | 29.040 | 30.161 |
| 0811f761 | miter | TO | TO | TO | TO |
| c7449e5b | multiplier-circuit-miters | TO | TO | TO | TO |
| a7088377 | multiplier-verification | 0.419 | 0.418 | 0.411 | 0.405 |
| 296fd43e | oddball-weighing | TO | 51.763 | 41.997 | TO |
| 22c8d6aa | ordering-principle-xor | TO | TO | TO | TO |
| 9a296539 | perfect-matching | TO | TO | TO | TO |
| 3aef3d8d | pigeon-hole | TO | TO | TO | TO |
| 1a3320d3 | planning | TO | TO | TO | TO |
| 9c4892c9 | relational-dependencies | 0.335 | 0.313 | 0.366 | 0.312 |
| 2e808d21 | risc-instruction-removal-golcrest | TO | TO | TO | TO |
| ba5451ca | scheduling | TO | TO | TO | TO |
| 7f7109dc | scheduling | 0.894 | 0.898 | 1.031 | 0.657 |
| 37202173 | scheduling | TO | TO | TO | TO |
| 663bb565 | set-covering | 9.524 | 10.728 | 11.012 | 9.989 |
| 16a0949c | software-verification | TO | TO | TO | TO |
| c98459d6 | software-verification | OOM | OOM | OOM | OOM |
| b3cf73d0 | software-verification | TO | TO | TO | TO |
| 74acaa62 | sorting-networks | TO | TO | TO | TO |
| 958fd8bd | stable-semantics | 26.999 | 42.644 | 32.294 | 35.462 |
| 39fba358 | subgraph-isomorphism | TO | TO | TO | TO |
| 8ab56bb3 | test-configuration | TO | TO | TO | TO |
| 82cad197 | tree-decomposition | TO | TO | TO | TO |
| bd0b055b | trigonometric-functions | TO | TO | TO | TO |
| 8fa526d2 | trigonometric-functions | TO | TO | TO | TO |
| c23aed72 | tseitin-formulas | TO | TO | TO | TO |
| ff5170c6 | tseitin-formulas | TO | TO | TO | TO |
