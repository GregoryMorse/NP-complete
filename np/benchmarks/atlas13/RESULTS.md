# Atlas 1.3 long evaluation

The primary comparison at fixed CaDiCaL produced **1 win and 0 losses** against 1.2.1, with 58 shared solves and 56 shared misses. Total PAR-2 saving was +264.33 seconds.

See the [interpretation](FINDINGS.md) for attribution and research priorities. Open the [offline comparison](compare.html) locally to filter cases and compare any two arms.

The [protocol](LONG.md) reserved 115 historical inputs with 16 family labels absent from the 2025 and 2026 metadata. All seven configurations ran on every input. Each case used one physical core for all arms, in a predetermined order. Seed zero and a single observation per cell limit timing comparisons. Label separation cannot establish that the mathematics or solver training data are independent.

## Primary cutoff of 300 seconds

The totals include dispatch and proof assembly. Verified answers earn their solver wall time. Every miss costs 600 seconds. The family mean gives each of the 16 families one vote after averaging PAR-2 within each family. Lower is better for both PAR-2 columns. Checking is timed separately. Peak is the largest per-job cgroup memory peak, including verification.

| Configuration | SAT | UNSAT | Total | PAR-2 sum (s) | Family mean (s) | Check (s) | Peak GiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| CaDiCaL 3.1.0 | 44 | 13 | **57** | 38,138.70 | 286.74 | 377.73 | 11.18 |
| Kissat 4.0.4 | 43 | 6 | **49** | 42,057.46 | 312.26 | 7,304.20 | 11.18 |
| AE-Kissat-MAB | 44 | 6 | **50** | 42,077.00 | 313.96 | 8,609.88 | 11.18 |
| 1.2.1 + CaDiCaL | 44 | 14 | **58** | 37,565.82 | 249.50 | 375.76 | 11.18 |
| 1.3 + CaDiCaL | 45 | 14 | **59** | 37,301.48 | 247.82 | 375.48 | 11.18 |
| 1.3 + Kissat | 44 | 7 | **51** | 40,936.42 | 271.84 | 7,306.28 | 11.18 |
| 1.3 + AE | 44 | 7 | **51** | 41,315.68 | 275.47 | 8,609.07 | 11.18 |

Wins and losses count exclusive verified solves. Positive savings favour the first arm. The final three comparisons explore fallback differences.

| First | Reference | Wins | Losses | Both | Neither | Saved PAR-2 (s) |
|---|---|---:|---:|---:|---:|---:|
| 1.3 + CaDiCaL | 1.2.1 + CaDiCaL | 1 | 0 | 58 | 56 | +264.33 |
| 1.3 + CaDiCaL | CaDiCaL 3.1.0 | 2 | 0 | 57 | 56 | +837.21 |
| 1.3 + Kissat | Kissat 4.0.4 | 2 | 0 | 49 | 64 | +1,121.05 |
| 1.3 + AE | AE-Kissat-MAB | 2 | 1 | 49 | 63 | +761.32 |
| 1.3 + AE | 1.3 + CaDiCaL | 2 | 10 | 49 | 54 | -4,014.19 |
| 1.3 + Kissat | 1.3 + CaDiCaL | 4 | 12 | 47 | 52 | -3,634.93 |
| 1.3 + AE | 1.3 + Kissat | 3 | 3 | 48 | 61 | -379.26 |

## Verification and attribution

| Configuration | Model | LRAT | DRAT | Solve timeout | Solve OOM | Check timeout | Check OOM | Check error | Other misses |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| CaDiCaL 3.1.0 | 44 | 13 | 0 | 47 | 11 | 0 | 0 | 0 | 0 |
| Kissat 4.0.4 | 43 | 0 | 6 | 46 | 8 | 11 | 1 | 0 | 0 |
| AE-Kissat-MAB | 44 | 0 | 6 | 45 | 6 | 14 | 0 | 0 | 0 |
| 1.2.1 + CaDiCaL | 44 | 14 | 0 | 45 | 12 | 0 | 0 | 0 | 0 |
| 1.3 + CaDiCaL | 45 | 14 | 0 | 45 | 11 | 0 | 0 | 0 | 0 |
| 1.3 + Kissat | 44 | 1 | 6 | 44 | 8 | 12 | 0 | 0 | 0 |
| 1.3 + AE | 44 | 1 | 6 | 44 | 6 | 14 | 0 | 0 | 0 |

Every successful rewrite used CaDiCaL. Direct frontend answers and rewrites are identified from the recorded stages. A backend-only win cannot establish a new inference from the frontend.

- **1.2.1 + CaDiCaL** recorded applied 18, cap 22, front 1, size 44, skip 18, unreported 12. Verified routes were backend 56, graph 1, slice 1.
- **1.3 + CaDiCaL** recorded applied 20, cap 20, front 1, size 45, skip 18, unreported 11. Verified routes were backend 57, graph 1, slice 1.
- **1.3 + Kissat** recorded applied 20, cap 20, front 1, size 48, skip 18, unreported 8. Verified routes were backend 49, graph 1, slice 1.
- **1.3 + AE** recorded applied 20, cap 20, front 1, size 50, skip 18, unreported 6. Verified routes were backend 49, graph 1, slice 1.

All seven arms missed 51 inputs (10 SAT and 41 UNSAT).

### Exclusive solves at 300 seconds

**1.3 + CaDiCaL versus 1.2.1 + CaDiCaL**

- Wins were `12b4a08e` heule-folkman (backend, 291.817 s).
- Losses were none.

**1.3 + CaDiCaL versus CaDiCaL 3.1.0**

- Wins were `12b4a08e` heule-folkman (backend, 291.817 s), `a64f3c1a` long-learned-clauses (graph, 0.005 s).
- Losses were none.

**1.3 + Kissat versus Kissat 4.0.4**

- Wins were `0a27eb7c` heule-nol (slice, 81.326 s), `a64f3c1a` long-learned-clauses (graph, 0.005 s).
- Losses were none.

**1.3 + AE versus AE-Kissat-MAB**

- Wins were `0a27eb7c` heule-nol (slice, 81.946 s), `a64f3c1a` long-learned-clauses (graph, 0.006 s).
- Losses were `30f0db84` heule-folkman (backend, 258.139 s).

## Family breakdown at 300 seconds

Cells give **solved / mean PAR-2 seconds**. C, K and AE stand for the three stock engines. Prev uses 1.2.1 with CaDiCaL. A-C, A-K and A-AE use 1.3 with the named fallback. Four families account for 78 of 115 cases, so the two weighting schemes can rank arms differently.

| Family | n | C | K | AE | Prev | A-C | A-K | A-AE |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| binary-pigeon-hole | 1 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 |
| brent-equations | 19 | 16 / 109.67 | 16 / 104.18 | 16 / 108.70 | 16 / 109.81 | 16 / 109.92 | 16 / 104.16 | 16 / 108.63 |
| clique-width | 1 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 |
| hashtable-safety | 20 | 7 / 471.01 | 0 / 600.00 | 0 / 600.00 | 7 / 470.82 | 7 / 472.75 | 0 / 600.00 | 0 / 600.00 |
| heule-folkman | 11 | 4 / 422.36 | 9 / 214.99 | 7 / 313.20 | 4 / 422.30 | 5 / 394.18 | 9 / 213.99 | 6 / 343.99 |
| heule-nol | 11 | 11 / 36.12 | 7 / 297.46 | 9 / 213.83 | 11 / 38.28 | 11 / 38.59 | 8 / 250.94 | 10 / 168.58 |
| interval-matching | 20 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 |
| long-learned-clauses | 1 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 1 / 0.0052 | 1 / 0.0046 | 1 / 0.0045 | 1 / 0.0058 |
| parity-games | 1 | 1 / 0.46 | 1 / 2.10 | 1 / 2.11 | 1 / 0.65 | 1 / 0.64 | 1 / 2.32 | 1 / 2.34 |
| pebbling | 2 | 2 / 0.26 | 2 / 0.75 | 2 / 0.42 | 2 / 0.37 | 2 / 0.40 | 2 / 0.88 | 2 / 0.56 |
| popularity-similarity | 1 | 1 / 54.80 | 1 / 31.28 | 1 / 51.39 | 1 / 56.39 | 1 / 54.91 | 1 / 31.51 | 1 / 49.47 |
| product-configuration | 1 | 1 / 0.0074 | 1 / 0.0038 | 1 / 0.0038 | 1 / 0.12 | 1 / 0.12 | 1 / 0.11 | 1 / 0.11 |
| profitable-robust-production | 19 | 10 / 304.20 | 10 / 294.98 | 11 / 281.67 | 10 / 304.40 | 10 / 304.46 | 10 / 295.04 | 11 / 281.69 |
| sgen | 4 | 3 / 188.98 | 1 / 450.40 | 1 / 452.06 | 3 / 188.80 | 3 / 189.03 | 1 / 450.42 | 1 / 452.08 |
| test-configuration | 2 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 | 0 / 600.00 |
| theorem-proving | 1 | 1 / 0.0177 | 1 / 0.0122 | 1 / 0.0140 | 1 / 0.0370 | 1 / 0.0395 | 1 / 0.0332 | 1 / 0.0338 |

Each pair below gives **wins / losses** for the first arm.

| Family | A-C vs Prev | A-C vs C | A-K vs K | A-AE vs AE |
|---|---:|---:|---:|---:|
| binary-pigeon-hole | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| brent-equations | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| clique-width | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| hashtable-safety | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| heule-folkman | 1 / 0 | 1 / 0 | 0 / 0 | 0 / 1 |
| heule-nol | 0 / 0 | 0 / 0 | 1 / 0 | 1 / 0 |
| interval-matching | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| long-learned-clauses | 0 / 0 | 1 / 0 | 1 / 0 | 1 / 0 |
| parity-games | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| pebbling | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| popularity-similarity | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| product-configuration | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| profitable-robust-production | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| sgen | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| test-configuration | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| theorem-proving | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |

## Secondary cutoff of 60 seconds

This slice counts verified answers produced within 60 seconds in the same trials. It retains the 600-second checker allowance. Misses cost 120 seconds. The longer runs were never restarted to obtain this slice.

| Configuration | SAT | UNSAT | Total | PAR-2 sum (s) | Family mean (s) |
|---|---:|---:|---:|---:|---:|
| CaDiCaL 3.1.0 | 34 | 6 | 40 | 9,558.68 | 69.28 |
| Kissat 4.0.4 | 32 | 6 | 38 | 9,880.24 | 71.62 |
| AE-Kissat-MAB | 31 | 6 | 37 | 10,095.04 | 73.68 |
| 1.2.1 + CaDiCaL | 33 | 7 | 40 | 9,505.73 | 62.27 |
| 1.3 + CaDiCaL | 33 | 7 | 40 | 9,509.72 | 62.21 |
| 1.3 + Kissat | 31 | 7 | 38 | 9,824.54 | 64.53 |
| 1.3 + AE | 30 | 7 | 37 | 10,025.07 | 66.26 |

| First | Reference | Wins | Losses | Both | Neither | Saved PAR-2 (s) |
|---|---|---:|---:|---:|---:|---:|
| 1.3 + CaDiCaL | 1.2.1 + CaDiCaL | 0 | 0 | 40 | 75 | -3.99 |
| 1.3 + CaDiCaL | CaDiCaL 3.1.0 | 1 | 1 | 39 | 74 | +48.96 |
| 1.3 + Kissat | Kissat 4.0.4 | 1 | 1 | 37 | 76 | +55.70 |
| 1.3 + AE | AE-Kissat-MAB | 1 | 1 | 36 | 77 | +69.97 |
| 1.3 + AE | 1.3 + CaDiCaL | 3 | 6 | 34 | 72 | -515.35 |
| 1.3 + Kissat | 1.3 + CaDiCaL | 5 | 7 | 33 | 70 | -314.82 |
| 1.3 + AE | 1.3 + Kissat | 2 | 3 | 35 | 75 | -200.53 |

<details>
<summary>Family breakdown at 60 seconds</summary>

| Family | n | C | K | AE | Prev | A-C | A-K | A-AE |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| binary-pigeon-hole | 1 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 |
| brent-equations | 19 | 14 / 32.81 | 16 / 28.39 | 16 / 32.91 | 14 / 32.81 | 14 / 32.83 | 16 / 28.37 | 15 / 35.98 |
| clique-width | 1 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 |
| hashtable-safety | 20 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 |
| heule-folkman | 11 | 1 / 111.37 | 2 / 108.00 | 1 / 111.59 | 1 / 111.49 | 1 / 111.48 | 1 / 113.58 | 1 / 111.43 |
| heule-nol | 11 | 9 / 39.50 | 3 / 97.43 | 3 / 97.53 | 8 / 45.00 | 8 / 45.43 | 3 / 97.55 | 3 / 97.47 |
| interval-matching | 20 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 |
| long-learned-clauses | 1 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 1 / 0.0052 | 1 / 0.0046 | 1 / 0.0045 | 1 / 0.0058 |
| parity-games | 1 | 1 / 0.46 | 1 / 2.10 | 1 / 2.11 | 1 / 0.65 | 1 / 0.64 | 1 / 2.32 | 1 / 2.34 |
| pebbling | 2 | 2 / 0.26 | 2 / 0.75 | 2 / 0.42 | 2 / 0.37 | 2 / 0.40 | 2 / 0.88 | 2 / 0.56 |
| popularity-similarity | 1 | 1 / 54.80 | 1 / 31.28 | 1 / 51.39 | 1 / 56.39 | 1 / 54.91 | 1 / 31.51 | 1 / 49.47 |
| product-configuration | 1 | 1 / 0.0074 | 1 / 0.0038 | 1 / 0.0038 | 1 / 0.12 | 1 / 0.12 | 1 / 0.11 | 1 / 0.11 |
| profitable-robust-production | 19 | 8 / 81.53 | 10 / 67.61 | 10 / 70.89 | 8 / 81.70 | 8 / 81.70 | 10 / 67.67 | 10 / 70.64 |
| sgen | 4 | 2 / 67.71 | 1 / 90.40 | 1 / 92.06 | 2 / 67.68 | 2 / 67.76 | 1 / 90.42 | 1 / 92.08 |
| test-configuration | 2 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 | 0 / 120.00 |
| theorem-proving | 1 | 1 / 0.0177 | 1 / 0.0122 | 1 / 0.0140 | 1 / 0.0370 | 1 / 0.0395 | 1 / 0.0332 | 1 / 0.0338 |

Each pair below gives **wins / losses** for the first arm.

| Family | A-C vs Prev | A-C vs C | A-K vs K | A-AE vs AE |
|---|---:|---:|---:|---:|
| binary-pigeon-hole | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| brent-equations | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 1 |
| clique-width | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| hashtable-safety | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| heule-folkman | 0 / 0 | 0 / 0 | 0 / 1 | 0 / 0 |
| heule-nol | 0 / 0 | 0 / 1 | 0 / 0 | 0 / 0 |
| interval-matching | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| long-learned-clauses | 0 / 0 | 1 / 0 | 1 / 0 | 1 / 0 |
| parity-games | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| pebbling | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| popularity-similarity | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| product-configuration | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| profitable-robust-production | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| sgen | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| test-configuration | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| theorem-proving | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |

</details>

## All 115 cases

Cells show solve seconds at the primary cutoff. Bold times identify a direct frontend answer or a completed rewrite. TO means solver timeout and CT means checker timeout. The [input locks](long_inputs0.json) and [second shard](long_inputs1.json) contain the full GBD identifiers.

| Family | GBD | Truth | C | K | AE | Prev | A-C | A-K | A-AE |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| binary-pigeon-hole | `fa5c6d67` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| brent-equations | `18babbd2` | SAT | 0.223 | 7.32 | 7.89 | 0.263 | 0.273 | 7.63 | 7.72 |
| brent-equations | `1932e1e8` | SAT | 9.53 | 52.62 | 38.97 | 9.09 | 9.39 | 51.17 | 37.21 |
| brent-equations | `19c6a291` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| brent-equations | `1d1af993` | SAT | 0.210 | 0.999 | 1.05 | 0.259 | 0.258 | 1.03 | 1.10 |
| brent-equations | `41c39c9a` | SAT | 0.241 | 1.04 | 2.18 | 0.289 | 0.288 | 1.04 | 2.19 |
| brent-equations | `4fd2e4e6` | SAT | 0.228 | 1.29 | 1.50 | 0.274 | 0.282 | 1.34 | 1.54 |
| brent-equations | `6e9cae51` | SAT | 120.34 | 43.82 | 59.69 | 120.41 | 121.57 | 43.84 | 60.42 |
| brent-equations | `82fe0a5b` | SAT | 0.198 | 2.35 | 22.56 | 0.241 | 0.242 | 2.28 | 22.39 |
| brent-equations | `8403d03d` | SAT | 0.236 | 5.62 | 7.74 | 0.283 | 0.305 | 5.83 | 7.64 |
| brent-equations | `8ade10da` | SAT | 0.215 | 0.854 | 3.29 | 0.252 | 0.246 | 0.954 | 3.33 |
| brent-equations | `96e01064` | SAT | 139.89 | 29.47 | 58.91 | 142.54 | 143.20 | 29.03 | 58.88 |
| brent-equations | `c115ebee` | SAT | 9.62 | 1.40 | 17.19 | 9.48 | 9.54 | 1.41 | 17.08 |
| brent-equations | `c9f7ca54` | SAT | 1.79 | 5.21 | 17.41 | 1.83 | 1.84 | 5.63 | 18.09 |
| brent-equations | `d89718e3` | SAT | 0.254 | 2.00 | 8.93 | 0.305 | 0.309 | 1.97 | 8.76 |
| brent-equations | `d8fa4265` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| brent-equations | `eca36923` | SAT | 0.209 | 6.71 | 0.874 | 0.253 | 0.248 | 6.59 | 0.891 |
| brent-equations | `f0895a59` | SAT | 0.246 | 17.35 | 7.83 | 0.294 | 0.293 | 17.87 | 7.57 |
| brent-equations | `f08b3567` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| brent-equations | `fab0db1a` | SAT | 0.244 | 1.34 | 9.29 | 0.291 | 0.293 | 1.38 | 9.22 |
| clique-width | `4e366e72` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| hashtable-safety | `08455b2e` | UNSAT | 219.58 | CT | CT | 215.39 | 220.15 | CT | CT |
| hashtable-safety | `15a2ec07` | UNSAT | OOM | OOM | OOM | OOM | OOM | OOM | OOM |
| hashtable-safety | `28857e68` | UNSAT | 258.69 | CT | CT | 259.73 | 286.85 | CT | CT |
| hashtable-safety | `29505dfc` | UNSAT | OOM | OOM | OOM | OOM | TO | OOM | OOM |
| hashtable-safety | `45faf223` | UNSAT | OOM | OOM | OOM | OOM | OOM | OOM | OOM |
| hashtable-safety | `5a72cb58` | UNSAT | OOM | OOM | CT | OOM | OOM | OOM | CT |
| hashtable-safety | `6549f237` | UNSAT | OOM | OOM | OOM | OOM | OOM | OOM | OOM |
| hashtable-safety | `65b1e225` | UNSAT | 187.05 | CT | CT | 191.15 | 185.20 | CT | CT |
| hashtable-safety | `67a5b7cc` | UNSAT | OOM | OOM | CT | OOM | OOM | OOM | CT |
| hashtable-safety | `685d37e9` | UNSAT | 199.94 | CT | CT | 201.63 | 188.81 | CT | CT |
| hashtable-safety | `6dca14e1` | UNSAT | 243.67 | CT | CT | 240.11 | 246.36 | CT | CT |
| hashtable-safety | `6e31e88a` | UNSAT | TO | CHECK_OOM | CT | OOM | OOM | CT | CT |
| hashtable-safety | `8252d673` | UNSAT | TO | CT | CT | TO | TO | CT | CT |
| hashtable-safety | `9e7f2b92` | UNSAT | 258.00 | CT | CT | 262.94 | 268.19 | CT | CT |
| hashtable-safety | `a292411f` | UNSAT | OOM | OOM | OOM | OOM | OOM | OOM | OOM |
| hashtable-safety | `a9d081cb` | UNSAT | OOM | CT | CT | OOM | OOM | CT | CT |
| hashtable-safety | `bb804283` | UNSAT | OOM | OOM | OOM | OOM | OOM | OOM | OOM |
| hashtable-safety | `bc7dc7a8` | UNSAT | TO | CT | CT | TO | TO | CT | CT |
| hashtable-safety | `c40838cb` | UNSAT | 253.20 | CT | CT | 245.43 | 259.52 | CT | CT |
| hashtable-safety | `e5a72ac8` | UNSAT | TO | CT | CT | TO | TO | CT | CT |
| heule-folkman | `12b4a08e` | SAT | TO | 59.07 | 201.28 | TO | 291.82 | 61.90 | 199.62 |
| heule-folkman | `30f0db84` | SAT | TO | 164.63 | 258.14 | TO | TO | 152.80 | TO |
| heule-folkman | `461df1a7` | SAT | TO | 285.65 | TO | TO | TO | 288.35 | TO |
| heule-folkman | `72c0d81e` | SAT | 25.10 | 80.82 | 27.47 | 26.39 | 26.24 | 80.40 | 25.76 |
| heule-folkman | `773f3bd2` | SAT | 166.83 | 48.96 | 136.45 | 168.81 | 166.12 | 49.37 | 136.49 |
| heule-folkman | `77b7f7bb` | SAT | TO | 123.81 | 153.40 | TO | TO | 124.49 | 155.60 |
| heule-folkman | `b3167d99` | SAT | TO | 116.33 | TO | TO | TO | 106.91 | TO |
| heule-folkman | `d40a6882` | SAT | 118.51 | 176.40 | 164.83 | 122.55 | 127.03 | 182.33 | 158.25 |
| heule-folkman | `e7248b57` | SAT | TO | TO | TO | TO | TO | TO | TO |
| heule-folkman | `eed5189b` | SAT | 135.57 | 109.17 | 103.64 | 127.52 | 124.80 | 107.37 | 108.12 |
| heule-folkman | `ef16970a` | SAT | TO | TO | TO | TO | TO | TO | TO |
| heule-nol | `05c8e94a` | SAT | 109.73 | 163.11 | 159.18 | 113.85 | 110.88 | 161.57 | 156.43 |
| heule-nol | `0a27eb7c` | SAT | 56.68 | TO | TO | **81.01** slice | **81.45** slice | **81.33** slice | **81.95** slice |
| heule-nol | `0d81711a` | SAT | 0.668 | 38.23 | 20.06 | 0.766 | 0.775 | 39.31 | 19.14 |
| heule-nol | `47e1ada0` | SAT | 93.17 | TO | TO | 91.32 | 92.40 | TO | TO |
| heule-nol | `50019e44` | SAT | 9.75 | 33.61 | 48.25 | 9.92 | 9.87 | 33.84 | 47.99 |
| heule-nol | `52aaf653` | SAT | 25.15 | 235.77 | 44.47 | 25.30 | 25.30 | 236.84 | 45.01 |
| heule-nol | `634a271f` | SAT | 48.39 | TO | 250.01 | 45.92 | 48.77 | TO | 257.92 |
| heule-nol | `994783ef` | SAT | 45.47 | 284.30 | 218.18 | 44.45 | 46.38 | 290.96 | 220.51 |
| heule-nol | `b8c7c777` | SAT | 2.35 | 39.84 | 98.25 | 2.48 | 2.49 | 39.90 | 97.58 |
| heule-nol | `c73edc35` | SAT | 2.96 | TO | 187.79 | 3.00 | 3.09 | TO | 200.62 |
| heule-nol | `de7a6b03` | SAT | 3.02 | 77.22 | 125.98 | 3.11 | 3.09 | 76.64 | 127.18 |
| interval-matching | `18416a9a` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `22d0a2fd` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `262009b8` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `34e5fd58` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `3f417428` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `4380f8ed` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `48ac8814` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `4f38f4b0` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `52be8740` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `5b3d8a44` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `67904554` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `8c7477dc` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `aa0d6b8c` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `b5b18034` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `b6c6f108` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `cd58fa8e` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `d89f0a7a` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `dd6ef995` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `e46bdd62` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| interval-matching | `f090d0d6` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| long-learned-clauses | `a64f3c1a` | UNSAT | TO | TO | TO | **0.005** graph | **0.005** graph | **0.005** graph | **0.006** graph |
| parity-games | `fdfcd52a` | SAT | 0.457 | 2.10 | 2.11 | 0.651 | 0.635 | 2.32 | 2.34 |
| pebbling | `17039a3e` | UNSAT | 0.126 | 0.200 | 0.229 | 0.229 | 0.226 | 0.303 | 0.335 |
| pebbling | `92d67957` | UNSAT | 0.389 | 1.30 | 0.609 | 0.504 | 0.576 | 1.46 | 0.787 |
| popularity-similarity | `2a53e9c6` | UNSAT | 54.80 | 31.28 | 51.39 | 56.39 | 54.91 | 31.51 | 49.47 |
| product-configuration | `fe19a31b` | UNSAT | 0.007 | 0.004 | 0.004 | 0.121 | 0.118 | 0.114 | 0.115 |
| profitable-robust-production | `090eefb9` | SAT | TO | TO | TO | TO | TO | TO | TO |
| profitable-robust-production | `1b86f59c` | SAT | 40.12 | 12.40 | 27.97 | 39.44 | 39.74 | 12.54 | 28.27 |
| profitable-robust-production | `1d42a7c3` | SAT | OOM | TO | TO | OOM | OOM | TO | TO |
| profitable-robust-production | `291c2b4f` | SAT | 83.82 | 36.55 | 44.14 | 84.22 | 85.02 | 36.78 | 43.97 |
| profitable-robust-production | `339b1cfd` | SAT | TO | TO | TO | TO | TO | TO | TO |
| profitable-robust-production | `3a7a64e1` | SAT | 19.67 | 18.43 | 22.23 | 19.35 | 21.07 | 18.36 | 18.27 |
| profitable-robust-production | `44ad104c` | SAT | 53.12 | 12.39 | 22.94 | 55.85 | 54.74 | 13.57 | 23.32 |
| profitable-robust-production | `93a87994` | SAT | 32.02 | 33.41 | 25.00 | 32.23 | 32.10 | 32.61 | 24.44 |
| profitable-robust-production | `9631e408` | SAT | 44.09 | 33.48 | 23.27 | 44.34 | 44.29 | 33.41 | 23.35 |
| profitable-robust-production | `98c6da97` | SAT | TO | TO | TO | TO | TO | TO | TO |
| profitable-robust-production | `a8366571` | SAT | TO | TO | TO | TO | TO | TO | TO |
| profitable-robust-production | `b44611ea` | SAT | 10.80 | 8.80 | 28.27 | 10.93 | 10.90 | 9.01 | 28.21 |
| profitable-robust-production | `bdc85226` | SAT | 66.94 | 34.18 | 36.35 | 67.01 | 67.32 | 34.36 | 36.31 |
| profitable-robust-production | `d3529338` | SAT | 14.59 | 6.55 | 27.51 | 14.77 | 15.01 | 6.69 | 26.68 |
| profitable-robust-production | `d46c3fc9` | SAT | TO | TO | TO | TO | TO | TO | TO |
| profitable-robust-production | `d66ab8bc` | SAT | TO | TO | TO | TO | TO | TO | TO |
| profitable-robust-production | `ddd3b434` | SAT | 14.65 | 8.42 | 9.22 | 15.41 | 14.51 | 8.34 | 9.32 |
| profitable-robust-production | `ea5b47b3` | SAT | OOM | TO | 284.82 | OOM | OOM | TO | 289.91 |
| profitable-robust-production | `fdc5aa7c` | SAT | TO | TO | TO | TO | TO | TO | TO |
| sgen | `26114429` | UNSAT | 7.73 | 1.60 | 8.26 | 7.80 | 7.84 | 1.68 | 8.32 |
| sgen | `2b60f9be` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| sgen | `328da796` | SAT | 125.08 | TO | TO | 124.47 | 125.09 | TO | TO |
| sgen | `41f4cb49` | SAT | 23.12 | TO | TO | 22.94 | 23.20 | TO | TO |
| test-configuration | `03a43a7e` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| test-configuration | `1ce81dbb` | UNSAT | TO | TO | TO | TO | TO | TO | TO |
| theorem-proving | `27b4fe4c` | UNSAT | 0.018 | 0.012 | 0.014 | 0.037 | 0.040 | 0.033 | 0.034 |

## Reproducibility

[Selection](long_plan.json) · [Freeze](long_freeze.json) · [Receipts](long_receipts.json) · [Trials 0](long_results0.json) · [Trials 1](long_results1.json) · [Report code](long_report.py)

The archives contain per-trial certificate digests, statuses, timings and memory observations. The workers removed temporary proofs and models after checking. Regenerate these tables from the archives with `python -m np.benchmarks.atlas13.long_report`.
