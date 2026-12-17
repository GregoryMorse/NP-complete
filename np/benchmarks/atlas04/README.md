# Atlas SAT 0.4 on unseen Main 2025 families

**Atlas verified 18 of 60 inputs and had the lowest total PAR-2 in this
run. Kissat verified the most inputs, 19.** The one-input difference
and the 58.54 s difference in total PAR-2 are too small to establish a
general ranking. This is a one-seed study on public inputs with a short
deadline. The panel is now retired.

[Tables and per-family results](RESULTS.md) · [Frozen selection](selection.json) ·
[Input hashes](inputs.json) · [Raw trials](fresh.json) · [Regression controls](regression.json)

| Engine | SAT | UNSAT | Verified | PAR-2 total, s |
| --- | ---: | ---: | ---: | ---: |
| Atlas 0.4 | 13 | 5 | 18 | 5,296.682 |
| Atlas `--plain` | 11 | 3 | 14 | 5,723.763 |
| CaDiCaL 3.1.0 | 11 | 3 | 14 | 5,719.923 |
| Kissat 4.0.4 | 12 | 7 | 19 | 5,355.223 |
| AE-Kissat-MAB | 12 | 5 | 17 | 5,581.887 |

## Which techniques transferred?

Compared with CaDiCaL and plain Atlas, Atlas gained five cases and lost
one. Three gains have direct structural evidence.

| Family | Technique | Certificate | Solve, ms | Check, ms |
| --- | --- | --- | ---: | ---: |
| Pigeon-hole | Hall contradiction | 7,500 LRAT additions | 15.96 | 15.23 |
| FPGA routing | Hall contradiction | 2,092 LRAT additions | 5.23 | 7.42 |
| Minimal-disagreement parity | Affine sampling | Checked SAT model | 42.24 | 8.67 |

On FPGA routing, both Kissat variants also verified UNSAT, in 48.37 s
and 57.97 s respectively. None of the four controls verified the other
two cases. The additional Atlas gains on `random-csp` and `unknown-cases`
report CDCL. The loss is `maximum-constraint-partition`, where both
CaDiCaL controls and both Kissat variants finished. These records alone
cannot identify which search decisions caused the changes.

The new dense support path delivered **zero** fresh refutations. In a
[post-score screen-only measurement](screen.json), nine fresh inputs
met the header thresholds. Three passed the binary sample, `puzzle`,
`subgraph-isomorphism` and `rbsat`. The first finished in CDCL. The
other two timed out, so the trial records cannot say where their time
went. The same screen selected just the two GI inputs among the 52
development cases. Across five passes per input on all 112 warm files,
the slowest measured screen was 0.718 ms. The timer includes reopening
and reading the header and bounded sample. It excludes process startup,
full extraction and search. The highest available in-solver screen
reading was 0.984 ms. Timeouts lack counters. Neither observation is
a worst-case guarantee. We reduced the development sample from 4,096
to 2,048 before freezing.

### Scoring sensitivities

The full panel yielded 59 verified SAT models, 23 accepted UNSAT proofs,
214 solver timeouts, three cgroup kills and one proof-check timeout.
The three kills were on the same 3.65 GB formula. Both Kissat variants
verified models there. On `software-verification`, Kissat claimed UNSAT in
36.70 s. Its 1,295,264,203-byte DRAT proof exceeded the 300 s check
limit. It earned no credit. If that claim had verified within budget,
Kissat would have led on both measures. No other validation failed.

Kissat used 435.22 s on credited trials, against 256.68 s for Atlas.
Its one fewer failure saves 120 s of penalties, leaving Atlas ahead by
58.54 s. Solver time excludes independent checking. Across all engines
25 distinct inputs got at least one verified answer.

## Is a short Atlas start worth it?

Atlas and Kissat share 13 verified answers. Atlas alone verified five
relative to Kissat and Kissat alone six. Their union of 24/60 spends up
to twice the solver budget. To estimate a single-budget alternative,
we examined [static cutoffs](RESULTS.md#exploratory-timing-simulation)
**after** scoring. Using only verified answers and the recorded times,
five seconds of Atlas then 55 s of Kissat would cover 22/60 for an
estimated PAR-2 of 5,004.89 s. This calculation assumes a clean restart,
zero handoff overhead and repeatable timings. It is an exploratory
estimate on the data used to choose the cutoff.

We then measured an [actual handoff](handoff.py) separately on the 40
retired inputs, with seed zero, new controls and one 30 s budget per trial.
The low-memory experiment used 20 low-priority workers on separate cores
with the same 1.8 GB scope per trial. Each input randomized the three
engine choices on one core. Atlas gets five seconds. Only a timeout starts
a fresh Kissat process, using the remaining budget after cleanup. The
first proof file is discarded on timeout. No learned clauses transfer.
The same model and proof checks apply. The inputs are known development
cases. The different budget and distribution prevent this test from
validating the 22/60 estimate.

| Engine | Verified on 40 | Total PAR-2, s |
| --- | ---: | ---: |
| Atlas alone | 9 | 1,918.034 |
| Kissat alone | 9 | 1,967.242 |
| Atlas then Kissat | 10 | 1,936.217 |

[Raw stage records](handoff.json) show five Atlas solves, two memory kills
before switching and 33 second stages, of which five solved. Relative
to Kissat, switching gained the two GI instances but lost `09befe1f`
to a first-stage memory kill at 4.10 s. Relative to Atlas, it gained
four solves and lost three. Two of those lost cases took Atlas 5.58–5.59 s
alone. A third, edge matching, took 23.74 s. On diagnosis the switch
took 28.10 s and independent DRAT replay took an additional 282.58 s.
The single-engine union was 14. This trial supports keeping the handoff
experimental. It improved coverage by one but cost 18.18 s of PAR-2
relative to Atlas.

A useful next test is to separate the fast Hall, affine and GI attempts
from the choice of CDCL engine. Benchmark a structural pass followed by
one engine against the timed switch and both single-engine controls.
Measure failed attempts, memory kills and certificate costs as well as
verified solves. Symmetry breaking and structured bounded variable
addition remain separate experiments. This study provides no causal
estimate for either of them.

## What changed in 0.4

The default path can refute dense binary-exclusion instances before loading
the CDCL solver. The [screen and compiler](../../native_sat/PROOFS.md#projected-parity-tables)
require a complete proof. When planning fails, Atlas discards the entire
partial prefix. The solver receives the original input with no injected
clauses. The earlier [units-only comparison](../../research/neon/CRAFTED_GI.md)
gave no reason to enable injection.

On the crafted GI instance, the old and new proofs share their first
33,262 additions byte for byte. Ten six-variable parity tables feed
40 ternary equations to the existing parity engine. Each table needs
68 additions for splitting. The remaining contraction uses 612 additions
including 38 rotations. Both traces replay against the original CNF.

| Crafted GI proof | Added clauses | After projection | Widest addition | Fresh variables |
| --- | ---: | ---: | ---: | ---: |
| [RR132 pure RUP](../../research/neon/crafted_original.lrat.xz) | 105,997 | 72,735 | 14 | 0 |
| [RR133 extended LRAT](crafted_extension.lrat.xz) | 34,554 | 1,292 | 6 | 68 |

The new tail uses 98.2% fewer additions. The whole trace uses 67.4% fewer.
The comparison accounts for additions only. The new trace also has 343
deletion records covering 761 clauses. Its 15,064,132 bytes have SHA-256
`c54323a21ed81a3bc219c9fe3cf0a433ddfe769fd72675d3f13cd773ea590846`.
All three recorded seeds produced that hash. For shuffled CFI the proof
still matches [RR130](../../research/neon/cfi_original.lrat.xz).

The [Lean module](../../formal/NPFormal/ProjectedParity.lean) verifies the
Boolean transformation, including the unique auxiliary witness and exact
split cost for each width. It is separate from checking the generated LRAT.
The [native tests](../../tests/test_native_sat.py) include signed and
shuffled tables of widths 3–8, a higher-incidence dependency, and synthetic
six-regular cores on 16, 24 and 64 equations. The synthetic cores test the
compiler beyond the old 12-equation limit. They say nothing about how many
coordinates can be recovered from larger unseen GI formulas.

## Regression controls

* On the original 12 pilot instances with five seconds per solver, Atlas
  verified three and CaDiCaL two. The extra solve was the 100,000-equation
  Tseitin input at 2.880 s plus 9.142 s for replay. This exercises the
  existing RR127 path.
* On the retired 40 inputs with seeds 0, 1 and 2, the comparison changes
  only `--no-support` on the same binary. Atlas verified 27/120 against
  21/120 with the pass disabled. All six gains were GI trials, three per
  formula. The two formulas therefore account for two distinct gains.
  Across the other 38 cases the solved sets matched exactly. One
  `hardware-verification` trial (`b27017ca`, seed 0) hit the memory limit
  with Atlas and timed out in the control. Both received the full penalty.
* The limit on that comparison was 30 s. Both development sets used
  1,800,000,000 bytes per worker and the same 300 s independent proof
  check as the fresh study. Median solver wall times across the three
  seeds were 3.645 s for crafted GI and 4.512 s for shuffled CFI. These are
  integrated runs under concurrent load. The earlier standalone timings
  in [RR132](../../research/neon/CRAFTED_GI.md) use a different protocol.

## Selection and measurement

The [freeze commit](https://github.com/GregoryMorse/NP-complete/tree/6c7f8d87dbe7bcb3e31db832013b73de338e9ff5/np/benchmarks/atlas04)
predates access to the selected CNFs for this study. The
[metadata selector](panel.py) uses the [GBD Main 2025 listing](https://benchmark-database.de/?context=cnf&track=main_2025)
and excludes the 52 development inputs, their isohashes, and all 32
corresponding family labels. Of 64 eligible families with known reference
labels, 60 were selected by a deterministic salted ordering, one input
per family with distinct isohashes. The [selection](selection.json) has
30 SAT and 30 UNSAT labels. Those labels and filenames were public.
Different database family labels can represent similar mathematical tasks.

The [input commit](https://github.com/GregoryMorse/NP-complete/commit/af6a0eed3af138167b795ab99f09dc3d2e1193b0)
pins the SHA-256 of every archive and unmodified formula before scoring.
Input 18 exceeded the inherited download size limit. We resumed the fetch
with streaming ceilings of 2 GB compressed and 8 GB expanded. Its archive
was 438,414,116 bytes, expanding to 3,652,501,462 bytes. No input changed
and no solver ran during acquisition. [Replay](cache.py) checks the exact
locked sizes and hashes for oversized data.

The [runner](run.py) checks [native source, executable, checker and
driver hashes](freeze.json) before scoring. Each fresh input gets seed
zero on all five engines in pseudorandom order (schedule seed 410052)
on the same physical core. The 60 s solver timer covers process startup,
parsing, solving and writing output. Every claimed solution must pass
the [independent checks](../blind25/trial.py) for credit. SAT requires a
complete assignment checked against the original clauses. The three
CaDiCaL-based configurations use text LRAT and `lrat-check`. Both Kissat
variants use text DRAT and `drat-trim`. The two checkers have the same
time limit, but distinct proof formats have different replay costs.
Total PAR-2 counts each unsuccessful trial as 120 s on the fresh panel.
The union column measures complementarity, with a full budget per engine.

The host used AMD EPYC 7513 processors, Linux, GCC/G++ 11.5.0 and
Python 3.12.7. Ten low-priority workers on separate physical cores each
had a swap-disabled 12,000,000,000-byte cgroup including the checker.
The 120 GB maximum is below half of 251 GiB. The smaller regression
scopes allowed 24 workers. The runner checks headroom and load before
each launch. The OS may charge file caches against a scope. Child RSS
covers the larger of solver and checker peaks. Do not compare it with
solver-only RSS. Shared caches and concurrent workers can affect timing.

## Reproduce

The [regression](regression.json) and [fresh](fresh.json) records include
hashes for proofs and models. The two GI cases have traces retained here
for direct replay. The offline checks validate manifests, the full
schedule, status and scoring consistency, and archived proof identity.
The original runs performed model checks and proof replay.

```sh
python -B -m np.benchmarks.atlas04.report
python -B -m unittest np.benchmarks.atlas04.test_archive
(cd np/formal && lake build NPFormal.ProjectedParity)
```

For direct replay on Linux from the repository root, build the pinned
tools and populate the locked cache. Run heavy tasks under suitable limits.

```sh
python3 -B -m np.native_sat.build --fetch
python3 -B -m np.benchmarks.blind25.build --fetch
python3 -B -m np.benchmarks.atlas04.cache
xz -dc np/benchmarks/atlas04/crafted_extension.lrat.xz > np/tmp/blind25/rr133.lrat
np/tmp/native-sat-v1/lrat-check np/tmp/blind25/inputs/6ff70a3aaf261b35b0b072f454a756be.cnf np/tmp/blind25/rr133.lrat
```

The timing commands require Linux user systemd scopes, cgroup v2, spare
physical cores, free disk space and enough memory for the controller's
half-RAM check. The fresh command enforces the original binary hashes.
On a different build, record a separate local freeze and results directory
for any replication. Preserve the published archive. Timing checkpoints
are under `np/tmp/blind25/{regression04,fresh04}`.

```sh
python3 -B -m np.benchmarks.atlas04.run regression
python3 -B -m np.benchmarks.atlas04.run fresh
python3 -B -m np.benchmarks.atlas04.handoff
g++ -std=c++17 -O3 np/research/neon/support.cpp -o np/tmp/blind25/support
python3 -B -m np.benchmarks.atlas04.screen np/tmp/blind25/support > np/tmp/blind25/screen.json
```
