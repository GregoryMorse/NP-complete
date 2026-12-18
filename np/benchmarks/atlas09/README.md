# Atlas 0.9 on the retired Main 2026 panel

**14 of 44 verified** with the combined 0.9 controller and AE-Kissat-MAB
fallback. The 0.8 controller with the same fallback verified 12. The two
extra cases were `binary-tree-parity` and `linear-equations`. All 44 cases
were used for development. The [original held-out result](../atlas08/RESULTS.md)
remains 8/44. This study measures performance on known cases.

[Per-family results, PAR-2, checks and timings](RESULTS.md) ·
[Proof and model paths](../../native_sat/PROOFS.md#finite-field-models-and-or-projection)

## Backend comparison

We ran the 0.8 sources on the original hosts in a separate five-way
comparison. This incurred real frontend, fallback, assembly and checking
costs. On untouched inputs the three automatic configurations used
CaDiCaL 3.1.0, Kissat 4.0.4 or the AE-Kissat-MAB 2025 entrant. All
completed block rewrites used CaDiCaL and LRAT. The 0.8 adapter selects
AE by substituting the executable behind the Kissat CLI in a private
worker. In these two files the engine key `auto-a` identifies that
substitution even where the inner backend field says `kissat`.

| Run | Verified | PAR-2 sum | Check time |
|---|---:|---:|---:|
| Stock CaDiCaL | 5 | 4,778.44 s | 46.76 s |
| 0.8 + CaDiCaL | 9 | 4,297.87 s | 47.52 s |
| 0.8 + Kissat | 11 | 4,059.26 s | 80.87 s |
| 0.8 + AE | 12 | 3,974.32 s | 93.05 s |
| 0.9 + AE, separate follow-up | 14 | 3,712.47 s | 66.41 s |

On `ntil`, the 0.8 CaDiCaL route finished in 54.12 s and the stock
rerun in 55.77 s. The previous miss did not repeat. A single rerun
cannot attribute the original timeout to scheduling. Both AE routes
still timed out here. CaDiCaL remains the CLI default. Select AE with
`--backend ae` for the tested 0.9 configuration. No claim is made about
competition eligibility or a ranking outside this sample.

### What happened with CaDiCaL factor

The original 44 factor trials credited four SAT results. We counted two
validation errors as misses and retained the raw rows. Diagnostics on the
same CNFs identified two adapter issues.

* On `cardinality-constraints` the solver printed 102 extension IDs in
  addition to 647 original variables. Projecting the answer to the
  declared variable range and checking every original clause succeeded.
* On `or_randxor`, LRAT addition 54,396 listed RAT targets 54,395
  then 54,394. The pinned checker traverses them in increasing ID order.
  [The adapter](../../native_sat/rewrite/factor.py) moves whole RAT
  groups, preserving the initial RUP prefix and every local hint order.
  Reordering 394 lines produced an independently accepted 243,393,887-byte
  proof. The separate replay used the same raw proof SHA-256 as the
  diagnostic rerun. No premise or derived clause was added.

After fixing the adapters we repeated all 44 trials, charging projection
and conversion to the 60-second solver budget. CaDiCaL with factor
verified **6/44**, including `or_randxor` in 18.441 s and
`cardinality-constraints` in 0.739 s. It did not recover
`bioinformatics`. The 0.9 direct OR proof uses about 1/284 of the
factor proof's bytes. These measurements do not identify which internal
Kissat optimizations mattered.

## What the five algebraic misses contained

| Family | Observed structure | 0.9 solve | Independent check |
|---|---|---:|---:|
| `binary-tree-parity` | 857 complete XORs, 165 shortened by binaries | SAT 12.3 ms | 4.0 ms |
| `linear-equations` | 400 one-hot triples, 360 affine planes over GF(3) | SAT 27.7 ms | 26.2 ms |
| `or_randxor` | 572 active OR pairs, 600 XOR equations | UNSAT 25.7 ms | 20.2 ms |
| `xor-shifting` | 1,580 ternary XORs, 1,260 other gates backed by binary clauses, 32 units | Timeout | — |
| `equivalence-chain-principle` | 2,793 exact-one rows of width seven, 50,421 ternary implications, 56 units | Timeout | — |

The [independent count](structure.py) checks that all 165 missing clauses
are subsumed, forms a rank-1,019 system and checks all 16 remaining
assignments against the input. Exactly **one model** survives. For the
second case it checks all 1,200 binary exclusions, the 400 disjoint
choice rows and every forbidden four-tuple. Normalizing the first
coefficient to one gives a single affine equation per table. Rank 360
leaves 40 independent trits, hence **3^40 = 12,157,665,459,056,928,801
models**. These counts apply to the pinned inputs. The fast model
proposers by themselves do not certify counts.

For `or_randxor` the emitted 856,585-byte refutation has 13,158 OR
prefix additions and 5,758 parity additions, using a 190-equation
contradiction. The [replay](replay.py) checks the original input and
requires a byte-identical proof. The two model replays check the original
CNFs and hash only assignment lines, since timing comments vary.

## Discovery

The [instrumented 0.8 run](profile.py) covers all 14 original discovery
caps plus a non-capped graph-colouring control. Three uncapped measurements
per case reveal several distinct costs. On `subsumptiontest` loading alone
took a median 245 ms. On `ntil`, refinement took 6.9 ms, the initial
search 338 ms and the slice search 2.9 ms. On `boxfolding` slice search
itself took 189 ms. See the [complete phase table](RESULTS.md#where-the-old-90-ms-screen-spent-time).

The 0.9 automatic path skips block discovery beyond 120,000 clauses or
8 MB of input. Structural solving still runs first. This gate can miss
a small useful group inside a large formula. Explicit `--mode adaptive`
bypasses it. The follow-up recorded 19 size skips and four discovery
caps, compared with 14 caps on the original panel. Fewer caps do not
imply faster discovery on every case.

Slice discovery now seeds on each same-colour subset of at least three
literals inside a clause. It resolves competing owner tags at the seed's
width, preferring shorter clauses then higher degree. Every proposed
swap still requires full clause-image validation. Signed, shuffled
partial palettes and duplicate-owner controls pass. The only applied
rewrite on this panel was still `clique-formulas` via the original
group search. There is no demonstrated new real-case slice win.

## Protocol and evidence

All phases use the [0.8 input locks](../atlas08/README.md#frozen-panel),
seed zero, one case per family label, 60 seconds through assembly and a
separate 300 seconds for verification. A miss costs 120 seconds. Jobs
ran on the same host per case, on distinct physical cores, at low priority
with swap disabled and a 12,000,000,000-byte cgroup limit per job. Ten
jobs fit within half of each host's 251 GiB. Separate development tasks
also ran under small memory caps. The five-way comparison randomized
engine order per case. The combined build and adapter repeat ran later
and used fixed lanes. Timing differences between phases are descriptive.

| Evidence | First host | Second host |
|---|---|---|
| Five-way comparison | [110 trials](compare0.json) | [110 trials](compare1.json) |
| 0.9 follow-up | [22 trials](pilot0.json) | [22 trials](pilot1.json) |
| Factor repeat | [22 trials](repeat0.json) | [22 trials](repeat1.json) |
| Phase timings | [0](timing0.json) | [1](timing1.json) |
| CNF profiles | [0](profiles0.json) | [1](profiles1.json) |
| Independent counts | [0](structure0.json) | [1](structure1.json) |
| Structural replays | [0](replay0.json) | [1](replay1.json) |
| Factor diagnostics | [raw](factor0.json) / [fixed](repair0.json) | [raw](factor1.json) / [fixed](repair1.json) |

## Reproduction

Build the [pinned dependencies and frontend](../atlas08/README.md#reproduction).
The following commands run from the repository root. The replay downloads
only the three public cases used by the new passes.

```sh
python -m np.native_sat.rewrite.run input.cnf --mode auto --backend ae --proof result.proof
python -m np.benchmarks.atlas09.replay --fetch
python -m np.benchmarks.atlas09.report
python -m unittest np.tests.test_native_lifting np.tests.test_native_factor np.benchmarks.atlas09.test_evidence
```

The [comparison freeze](comparison-freeze.json) uses the 0.8 solver
sources at `852a91f`. The [pilot freeze](pilot-freeze.json) uses
`09be48c`. Both require the benchmark modules in this directory overlaid
in the corresponding checkout. Use separate work caches for each phase.
Absolute build paths and CaDiCaL's compilation timestamp affect executable
digests. The experiment used GCC 11.5, source-prefix mapping to the old
build root and a fixed SOURCE_DATE_EPOCH of 1797552000 for CaDiCaL. Only
CaDiCaL's executable hash differed from the 0.8 archive in the comparison.
For a different toolchain archive a separate local identity and record
the differences. Do not mix it into these logs.

Use Linux cgroup v2 with a delegated systemd user session and sufficient
RAM. Populate each shard with the 0.8 panel fetcher and check the locked
digests. Run `python3 -m np.benchmarks.atlas09.compare 0` on shard zero,
`python3 -m np.benchmarks.atlas09.pilot 0` in the 0.9 checkout, and
`python3 -m np.benchmarks.atlas09.repeat 0` after the factor adapter fix.
Use 1 for the other shard. The harness writes into ignored work caches.
The [Lean module](../../formal/NPFormal/OrProjection.lean) builds with
`lake build NPFormal.OrProjection` in `np/formal`. It covers local OR
semantics and the projection count, with independent checks of the
actual proof and models outside Lean.
