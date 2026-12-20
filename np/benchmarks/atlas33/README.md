# Atlas 3.0 held-out evaluation

**Atlas 3.0 matched 2.7 on every solved input with every backend.**
Both versions improved on all three stock engines in each sample.
The [full tables](RESULTS.md) give the solved IDs, individual times,
check costs, memory peaks and frontend paths. Study 33 freezes the
3.0 release at [2025299](freeze.json).

| Backend | Broad stock | Broad 2.7 | Broad 3.0 | Focus stock | Focus 2.7 | Focus 3.0 |
|---|---:|---:|---:|---:|---:|---:|
| CaDiCaL 3.1.0 | 9/32 | 11/32 | 11/32 | 2/22 | 9/22 | 9/22 |
| Kissat 4.0.4 | 10/32 | 12/32 | 12/32 | 4/22 | 10/22 | 10/22 |
| AE-Kissat-MAB | 10/32 | 11/32 | 11/32 | 2/22 | 9/22 | 9/22 |

In the primary comparison on 32 broad inputs, summed PAR-2 with
CaDiCaL was 2,669.84 s for 3.0, 2,671.30 s for 2.7 and 2,943.64 s
for stock. The 1.46 s release difference is too small to interpret
as a speed improvement in this single-seed run. Kissat with either
frontend led on solves in both samples. No Atlas run lost a stock
solve in its matched comparison.

The 540 scheduled trials include **486 scored** and **54 frontend
controls**. Among scored runs there were 95 checked SAT answers,
66 checked UNSAT answers, 316 solver timeouts and nine memory kills.
There were no failed checks or checker timeouts. All nine memory
kills came from the three configurations using CaDiCaL on the same
three inputs. Results are specific to 60 seconds and 4 GB per trial.
The two samples have different selection rules and stay separate.

## Where the solves came from

Both releases made the same ten decisions before CDCL on every
backend. The control with both new windows disabled reproduced all
ten and returned UNKNOWN on 31 inputs and timed out on 13.

* The broad gains over CaDiCaL were clique Hall on Petri net
  concurrency `e0617083` and Hall on mutilated chessboard `87040949`.
  All stock solvers missed the chessboard. Both Atlas releases also
  solved SAT random graph XOR `73063c62` in about 7 ms with the
  existing factored solver. All stock solvers solved it in 31-50 s.
* On the focused sample, both releases solved five of six Tseitin
  cases with the graph engine and two of three FPGA cases with
  Hall or clique Hall. Stock Kissat solved one of those seven.
  Neither frontend solved a graph isomorphism or relativized
  pigeonhole case here.
* One extra broad solve over stock Kissat, argumentation `89b778a6`,
  came through unchanged Kissat after both frontends missed. Stock
  timed out while the wrapped runs took 57.90 and 58.94 s. In a
  separate [90-second control](cutoff.json) after scoring, the
  three configurations ran concurrently on separate cores and
  verified SAT in 51.50, 51.89 and 52.01 s respectively. The
  near-cutoff difference stays in the score and provides no
  evidence of structural inference on that input.

After sealing the scores, we [replayed](replay.py) all ten
structural decisions with both frontends. Outputs matched across
versions, down to the packed assignment and all nine LRAT digests.
Each proof matched its timed runs and passed `lrat-check`. A separate
[Python checker](strict.py) replayed each distinct proof once,
including all 79,190 RUP, 49,425 non-vacuous RAT and 24,809 pure
pivot additions, **153,424 additions** in total. It processed
98,809 clause deletions and considered all original clauses for
possible opposite pivots, including uncited clauses. The replay
records for [broad](replay0.json) and [focus](replay1.json) contain
the assignment or proof digest, byte size and check counts. Large
CNFs and proof files are regenerated for replay.

## Did the longer windows buy anything?

A false activation is a granted extension without a checked
frontend answer. Each input supplies three backend-paired screens,
so the 12 support extensions below represent **four distinct CNFs**.

| Window | Broad false / screens | Focus false / screens | False / granted | Distinct inputs with a grant |
|---|---:|---:|---:|---:|
| Binary choice, 600 ms | 0/96 | 0/66 | undefined (0 grants) | 0/54 |
| Dense support, 6 s | 3/96 | 9/66 | 12/12 | 4/54 |

Support activated on 7.4% of screens overall. All four inputs were
graph isomorphism cases. Median frontend times were 1.21 s
(`4dfe7816`), 4.05 s (`161a7382`), 2.21 s (`2748e075`) and
3.02 s (`519ec7e2`). Across those 12 trials the frontend spent
**30.43 s above the initial 100 ms allowance**. This measures
additional screening time. PAR-2 already assigns a fixed cost to
timeouts. All three backends still solved `2748e075` after fallback.

For paired misses with CaDiCaL the median frontend time changed
from 60.10 to 59.35 ms on broad and from 32.68 to 35.76 ms on
focus. The maximum increased from 110 to 1,180 ms and from 108
to 4,043 ms respectively. Longer windows mainly affected the tail.

### Which encodings did the new passes encounter?

We ran the [release marker predicate](../../native_sat/completion.hpp)
again after scoring, then counted clause widths in all 23 inputs
from the four target families. The [broad](census0.json) and
[focused](census1.json) censuses also trace the support engine
without the frontend deadline. The observed markers agreed with
the timed grants on all inputs.

* **Wide XOR.** The six focused Tseitin inputs had maximum widths
  4, 4, 5, 3, 3 and 4 in draw order. None tested direct width-7
  or width-8 recovery.
* **Two-stage Hall.** All five relativized pigeonhole inputs had
  a clause wider than the [supported maximum](../../native_sat/dense_hall.cpp)
  of 24. Three had maximum widths 30, 65 and 90. The other two
  mixed width 8 with 160 or 170 and also exceeded 32,000 clauses.
  Increasing the time allowance alone cannot cover these shapes.
* **Binary clique Hall.** The FPGA width sets were {2,11}, {2,8}
  and {2,7}. None passed the uniform bit-bundle sample. The zero
  observed binary extensions leave the conditional failure rate
  unmeasured.
* **Dense support.** All 12 extended screens returned UNKNOWN
  before the 6 s deadline. The diagnostic reruns on all four
  inputs reported `exhausted=true` and `closed=false` inside the
  [support engine](../../native_sat/support_engine.hpp).
  On `4dfe7816` and `519ec7e2`, unary filtering left 16,960
  and 26,584 active classes, respectively. Neither residual
  produced any projected equations.

**Decision.** Preserve this freeze. Before changing the default,
test a stricter support trigger against the four false activations
and the earlier [positive controls](../atlas31/README.md).
A longer wall-clock limit alone would leave the internal search
limits in place. For new technique-specific tests, record encoding
coverage separately from family labels. The broad results give
no basis for a competition-wide ranking.

## Frozen evaluation

The [freeze](freeze.json) pins release [2025299](https://github.com/GregoryMorse/NP-complete/commit/20252994f61678f5c6348e830b6d497e47d0b93f)
and control [3bf1550](https://github.com/GregoryMorse/NP-complete/commit/3bf1550ac416a5b2e8662cb0657edd77b671feb4).
Both hosts reproduced all eight native digests before fetching CNFs,
including the 3.0 frontend from the [window study](../atlas31/windows.json)
and the 2.7 frontend from its [earlier freeze](../atlas29/freeze.json).
The runner also loads 2.7's own Python controller. No solver source
was changed during this study.

3.0 includes width-7/8 XOR extraction, two-stage Hall, binary clique Hall
and the increased dense support budget. Certified bucket elimination
is available with `--width=W` and was **off** in this evaluation.
Pocket clause injection remained offline. Neither symmetry rewriting
nor live inprocessing ran. These comparisons measure the default
release bundle. Only the two new deadlines have a separate ablation.

### Prior exposure and selection

We used [seven hash-locked GBD tables](selection.json) and inspected
no selected formula before freezing the executables and plan. The
[selector](select_cases.py) excludes GBD IDs and isomorphism hashes
from Main 2025 and 2026 and 17 prior input locks. Within Main 2020
through 2024 it keeps the first known-answer representative of each
remaining isomorphism hash in table order, then applies the earlier
study's 72-family allowlist. It ranks the resulting 873 representatives
by the digest of `atlas30-heldout-v1/` followed by the GBD ID.

* **Broad, primary.** The first 32 representatives span 19 families,
  with 19 SAT and 13 UNSAT labels. There was no status quota.
  The primary comparison is 3.0 with CaDiCaL against 2.7 with
  CaDiCaL and stock CaDiCaL, first by verified solves and then
  by summed PAR-2.
* **Focus, secondary.** From the remaining representatives we drew
  three FPGA routing cases (one SAT), eight graph isomorphism cases
  (two SAT), five UNSAT relativized pigeonhole and six UNSAT Tseitin
  cases. This deliberately concentrates the four families targeted
  during development. It includes every remaining eligible FPGA
  case. Family membership alone does not establish a specific
  encoding, XOR width or proof technique.

All 54 IDs and isomorphism hashes were absent from the tracked
`np` tree at the release revision. The [broad](inputs0.json) and
[focused](inputs1.json) locks bind both compressed and decompressed
inputs to the plan. Their raw digests were distinct and disjoint
from the [522 prior digests](retired.json). The holdout is by formula.
Some families, benchmark generators and encodings were familiar.
The isomorphism filter cannot guarantee disjoint mathematical content.

### Resources, pairing and credit

Each input ran ten configurations sequentially on one physical core,
in a deterministic order shuffled by GBD ID and arm name. The two
hosts ran 32 and 22 lanes respectively. A user cgroup v2 scope limited
each trial, including file cache and checking, to 4,000,000,000 bytes
rounded down to a page. Swap was disabled for the scope. Both hosts
had about 251 GiB total memory and were checked for load and available
RAM. The maximum simultaneous trial budgets were 128 and 88 decimal
GB respectively, below half of each machine's RAM.

Nine scored configurations give the three stock engines alone and
both Atlas versions with each engine. All used seed 0. The independent
tenth trial runs the 3.0 frontend alone with `binary_ms=0` and
`support_ms=0`. It keeps the same sampling code and planning window.
It cannot measure the cost of the sampling code itself.

The total solve deadline was 60 seconds including screening, launch
and proof output. An unsuccessful screen discards partial proofs and
hands the original CNF and remaining time to the stock backend.
Both versions start with the normal **100 ms** discovery allowance,
shorter than the earlier [2.7 study's](../atlas29/README.md) one second.
Planning can extend completion to 3 seconds. On 3.0 only, a binary
choice marker permits 600 ms and a dense support marker permits
6 seconds. These are total frontend deadlines measured from launch.
The comparison uses contemporaneous runs on the same formula.
Historical timings do not enter the scores.

Total SAT assignments were checked against the original CNF.
UNSAT requires `lrat-check` for text frontend LRAT or decoded CaDiCaL
binary LRAT, or `drat-trim` for the two binary DRAT backends. Proof
checking has a separate 180-second allowance. The binary writers
use 64 MiB cache advice. A missed deadline, memory kill, failed
check or UNKNOWN costs 120 seconds. Check-time totals include
completed successful checks only. The [receipts](receipts.json)
record the two result digests sealed before inspecting scores.

## Reproduction

Run the offline audit from the repository root. These commands do
not fetch any inputs.

```sh
python -B -m unittest np.benchmarks.atlas33.test_panel
python -B -m np.benchmarks.atlas33.report
```

To reconstruct the draw, run `python -B -m np.benchmarks.atlas33.select_cases`
with the seven pinned HTML tables in ascending year order in a
disposable checkout without `selection.json` or `retired.json` in
the study directory. Compare both digests with the freeze. This
requires byte-identical metadata snapshots.

For timed reproduction use a separate empty disposable Linux workspace
for each shard. Use the release revision with this study directory,
the control's `np/native_sat` and `np/optimality/memory.py` under
`old/`, and empty `np/__init__.py` and `old/np/__init__.py` files in
the disposable copies. Restore the four pinned CaDiCaL, drat-trim,
Kissat and AE source archives to the cache locations specified by the
[build code](../../native_sat/build.py) and [reference build](../blind25/build.py).
The runs used GCC 11.5.0, Python 3.12, an active systemd user manager
with cgroup v2 and free physical cores starting at CPU 32. Check free
RAM, load and disk before each run. Set `shard=0` or `shard=1` on
the respective hosts.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
nice -n 15 bash np/benchmarks/atlas26/build.sh
python3 -B -m np.benchmarks.atlas33.run freeze
sha256sum freeze.json
# Compare both freeze digests with the archived plan before fetching.
nice -n 15 python3 -B -m np.benchmarks.atlas33.run fetch "$shard"
sha256sum inputs.json
# Compare with the corresponding archived input lock before timing.
python3 -B -m np.benchmarks.atlas33.run run "$shard"
sha256sum measurements.json
# Separate, unscored certificate replay after sealing the measurements.
(ulimit -v 4500000 && nice -n 15 python3 -B -m np.benchmarks.atlas33.replay)
```

The runner writes its files at the scratch root. Keep them separate
from the checked-in study files. Solver and checker timing, especially
near the deadline, can vary on repetition.

To reproduce the separate diagnostics, run the following in the same
scratch workspace after scoring. The cutoff control uses three
additional free cores 54-56 on shard 0 and three 4 GB scopes.

```sh
export SOURCE_DATE_EPOCH=1797552000
compiler/g++ -O2 -Wall -Wextra -std=c++17 -DNDEBUG -DATLAS_FRONT_ONLY \
  -I np/native_sat np/benchmarks/atlas33/census.cpp np/native_sat/parity.cpp -o census
(ulimit -v 4100000 && nice -n 15 python3 -B -m np.benchmarks.atlas33.census)
if [ "$shard" = 0 ]; then
  python3 -B -m np.benchmarks.atlas33.cutoff
fi
```
