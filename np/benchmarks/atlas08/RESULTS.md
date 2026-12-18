# Atlas 0.8 on held-out Main 2026 families

One case per family label, one seed per engine. [Protocol and limitations](README.md). Time is in seconds. PAR-2 is the sum with a 120 s penalty for each unverified trial. Checking is separate. Peak is the largest job cgroup peak including file cache and checking.

| Engine | Verified | SAT | UNSAT | Misses | PAR-2 ↓ | Check time | Peak GiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| Atlas 0.8 | 8/44 | 5 | 3 | 36 | 4364.12 | 46.43 | 7.26 |
| CaDiCaL 3.1.0 | 5/44 | 5 | 0 | 39 | 4777.24 | 46.59 | 7.26 |
| Kissat 4.0.4 | 9/44 | 5 | 4 | 35 | 4312.08 | 100.64 | 2.80 |
| AE-Kissat-MAB | 10/44 | 6 | 4 | 34 | 4234.12 | 145.15 | 2.81 |

The union of verified solves covers 13/44 cases. Win and loss count exclusive verified solves, independent of speed on shared solves.

| Atlas vs | Win | Loss | Both | Neither |
|---|---:|---:|---:|---:|
| CaDiCaL 3.1.0 | 4 | 1 | 4 | 35 |
| Kissat 4.0.4 | 2 | 3 | 6 | 33 |
| AE-Kissat-MAB | 2 | 4 | 6 | 32 |

## Atlas routing

Stage times below add the structural pass and rewrite time, excluding CDCL and checking. A cap discards partial work and falls back on the input. A skip found no eligible plan.

| Stage | Trials | Verified | Median ms | Max ms |
|---|---:|---:|---:|---:|
| applied | 1 | 1 | 256.67 | 256.67 |
| cap | 14 | 2 | 170.32 | 256.31 |
| front | 3 | 3 | 9.83 | 30.27 |
| skip | 26 | 2 | 18.07 | 176.44 |

## Paired observations

Numbers are verified solve times. TO means the solver reached the limit. CHECK_TO means a checker timed out. S and U denote SAT and UNSAT. The host column identifies the shard in the raw logs.

| Family | Host | Class | Atlas | CaDiCaL | Kissat | AE | Atlas stage |
|---|---:|:---:|---:|---:|---:|---:|---|
| 01-integer-programming | 1 | S | TO | TO | TO | TO | skip |
| 2d-strip-packing | 0 | U | TO | TO | TO | TO | skip |
| agile | 1 | S | TO | TO | TO | 32.291 | cap discovery |
| algebra | 0 | S | TO | TO | TO | TO | skip |
| allowable-seqence | 0 | S | TO | TO | TO | TO | skip |
| antibandwidth | 0 | S | TO | TO | TO | TO | cap discovery |
| automata-synchronization | 1 | S | TO | TO | TO | TO | cap discovery |
| binary-tree-parity | 0 | S | TO | TO | TO | TO | skip |
| bioinformatics | 1 | U | TO | TO | 10.069 | 13.558 | cap discovery |
| boxfolding | 0 | S | TO | TO | TO | TO | cap discovery |
| cardinality-constraints | 1 | S | 6.186 | 6.165 | 11.623 | 16.676 | skip |
| chnl | 1 | U | TO | TO | TO | TO | cap discovery |
| clique-formulas | 1 | U | 0.403 | TO | 9.934 | 23.073 | applied |
| count | 0 | U | TO | TO | TO | TO | skip |
| cyclic-anti-bandwidth | 0 | S | TO | TO | TO | TO | skip |
| datapath-equivalence-checking | 1 | U | TO | TO | TO | TO | skip |
| ecc-equivalence-checking | 1 | S | 31.211 | 31.068 | 13.944 | 13.496 | skip |
| equivalence-chain-principle | 0 | U | TO | TO | TO | TO | skip |
| exam-scheduling | 0 | U | TO | TO | TO | TO | cap discovery |
| graph-coloring | 0 | U | TO | TO | TO | TO | skip |
| greentao | 1 | U | TO | TO | TO | TO | skip |
| lam-discrete-geometry | 0 | U | TO | TO | TO | TO | skip |
| lights-out | 0 | S | 0.010 | TO | TO | TO | front factored |
| linear-equations | 1 | S | TO | TO | TO | TO | skip |
| linvrinv | 0 | U | TO | TO | TO | TO | skip |
| maxsat-optimum | 0 | U | TO | TO | TO | TO | cap discovery |
| multiplier-circuit-miters | 0 | U | TO | TO | TO | TO | skip |
| ntil | 0 | S | TO | 54.476 | 32.125 | TO | cap discovery |
| or_randxor | 0 | U | TO | TO | 13.725 | 18.937 | skip |
| philips | 1 | U | TO | TO | TO | TO | skip |
| quantum-kochen-specker | 0 | U | TO | TO | TO | TO | cap discovery |
| ramsey | 1 | U | TO | TO | TO | TO | cap discovery |
| register-allocation | 1 | U | 0.008 | TO | 1.339 | 2.108 | front hall |
| sgen-balanced | 1 | U | TO | TO | TO | TO | skip |
| sliding-puzzle | 1 | S | TO | TO | TO | 15.509 | skip |
| social-golfer | 1 | S | TO | TO | TO | TO | cap discovery |
| st-connectivity-principle | 0 | U | TO | TO | TO | TO | skip |
| stable-semantics | 1 | S | 0.490 | 0.248 | 0.075 | 0.077 | cap discovery |
| subsumptiontest | 0 | S | 5.783 | 5.288 | 19.251 | 18.393 | cap discovery |
| sudoku-php | 1 | U | 0.030 | TO | TO | TO | front hall |
| tensors | 1 | S | TO | TO | TO | TO | skip |
| tree-decomposition | 0 | U | TO | TO | TO | TO | skip |
| trigonometric-functions | 1 | U | TO | TO | TO | TO | skip |
| xor-shifting | 1 | S | TO | TO | TO | TO | skip |
