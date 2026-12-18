# Atlas 0.6 experiments on 20 retired Main 2025 cases

**Keep both rewrites opt-in.** Neither increased verified solves over
its stock backend in this short run. The useful result is a checked route
for composing a signed symmetry comparison or a clause rewrite with an
independent UNSAT proof. [Implementation and exact counts](../../native_sat/rewrite/README.md)
and [Lean semantics](../../formal/NPFormal/CertifiedRewrite.lean) cover
different parts of this result.

## Main comparison

These are selected development cases from the [retired 0.4 panel](../atlas04/RESULTS.md).
One per family, seed 0. Each job gets ten seconds including rewrite,
backend, reconstruction and proof assembly. Model validation or proof
replay follows. An unverified answer costs 20 seconds, as does a timeout.
PAR-2 is summed over 20 jobs. The checker column sums the separate
verification times, including checker timeouts. The smallest differences
are below the precision this design can resolve reliably.

| Backend | Configuration | Verified | Wins / losses vs stock | Applied / cap | PAR-2 s | Check s |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| CaDiCaL 3.1.0 | Stock | 2 | — | — | 369.419 | 0.910 |
| | Built-in factor on | 1 | 0 / 1 | — | 383.106 | 0.002 |
| | BVA | 2 | 1 / 1 | 10 / 3 | 365.280 | 0.016 |
| | SBVA | 2 | 1 / 1 | 10 / 2 | 365.268 | 0.016 |
| | One symmetry | 2 | 0 / 0 | 3 / 1 | 369.512 | 0.901 |
| Kissat 4.0.4 | Stock | 2 | — | — | 369.900 | 129.565 |
| | Built-in structural on | 1 | 0 / 1 | — | 381.563 | 120.109 |
| | BVA | 2 | 0 / 0 | 10 / 2 | 371.538 | 130.037 |
| | SBVA | 2 | 0 / 0 | 10 / 3 | 369.638 | 129.804 |
| | One symmetry | 2 | 0 / 0 | 3 / 2 | 370.141 | 129.748 |

The pinned binaries reported `factor=false` for CaDiCaL, and
`factor=true`, `preprocessfactor=true`, `factorstructural=false` for
Kissat. The two built-in controls change just one setting each. The
external rewrites retain the stock backend settings. No Atlas 0.5
frontend or pause/resume was used in this comparison. The cap column
counts processes that missed 250 ms and fell back to the original input.
Other unapplied trials skipped rewriting.

Of [200 jobs](ablation.json), 12 returned validated models, six returned
checked proofs, 177 timed out in the solve budget and five timed out in
DRAT checking. Those five are the Kissat configurations on `reg-n`.
All produced the same 15,430,912-byte trace by SHA-256. The
[previous trial](../atlas04/fresh.json#L5389-L5412) checked that digest
in 128.259 seconds. Here the deadline was 120 seconds. None receives
credit here.

## What changed across seeds

Both rectangle variants with CaDiCaL solved `purdom-instances` in
4.76–4.78 seconds. They made 50 rewrites saving 465 clauses, used **zero**
structural tie-breaks and returned identical model digests. Both also lost
`set-covering`, which stock CaDiCaL refuted in 8.93 seconds. Across the ten
applicable cases the structural version evaluated 777 ties per backend.
A tie evaluation can leave the chosen literal unchanged.

We then selected those two cases for [48 additional trials](seeds.json)
under the same limits. The entries below are verified counts **only on
seeds 1–4**. This follow-up tests seed sensitivity on known cases.

| Family | Backend | Stock | BVA | SBVA |
| --- | --- | ---: | ---: | ---: |
| purdom-instances | CaDiCaL | 0 | 0 | 0 |
| purdom-instances | Kissat | 0 | 0 | 0 |
| set-covering | CaDiCaL | 0 | 0 | 1 |
| set-covering | Kissat | 4 | 4 | 4 |

The one additional CaDiCaL refutation was seed 3, 9.385 seconds, with
LRAT replay. There is too little evidence to infer a reliable speedup.

## Signed involutions followed by Hall

The [initial run](pilot.json) retains 19 complete pairs of five
configurations on each backend. It used unsigned permutation candidates.
No symmetry was applied. A DRAT timeout interrupted the remaining family,
`reg-n`, after its first job. We repeated **all** families with separate
trial scopes, explicit checker-timeout handling and signed row matching.
The table above uses only the repeat.

The signed detector found three symmetries. Each timed out with both stock
backends. In a separate composition test we applied the Atlas 0.5 Hall
frontend to two rewritten formulas and replayed the joined LRAT files
against the original DIMACS. Both cases already had direct Hall proofs in
0.5. This demonstrates interoperability. It adds no new solved families.

| Case | Moved variables | Touched clauses | Prefix additions | Joined additions |
| --- | ---: | ---: | ---: | ---: |
| [fpga-routing](certificates/fpga-routing.lrat.xz) | 20 | 192 | 469 | 2,561 |
| [pigeon-hole](certificates/pigeon-hole.lrat.xz) | 30 | 647 | 1,419 | 8,919 |
| relativized-pigeon-hole | 100 | 452 | 1,309 | no joined proof tested |

## Reproduction

The Linux runs used GCC 11.5.0 and low-priority isolated jobs with
1,800,000,000 bytes each and swap disabled. The repeat ran up to 16 jobs
at once on an idle 128-logical-CPU server. The largest recorded cgroup
peak was 398,381,056 bytes. Jobs were not CPU-pinned. Each family has a
deterministic shuffled order of configurations. Scheduling prioritized
the slow-checking `reg-n` jobs. The follow-up ran eight workers at most.
This design measures the rewrites under a short budget. It cannot rank
competition solvers or predict performance on an untouched panel.

Use the [build commands](../../native_sat/rewrite/README.md) with
`--fetch` on the two dependency builds for a cold cache. The following
commands validate the archive and replay the two compressed proofs.

```sh
python -m unittest np.benchmarks.atlas06.test_evidence
python -m np.benchmarks.atlas06.cases
python -m np.native_sat.build --frontend-only
python -m np.benchmarks.atlas06.compose
```

[Input hashes](../atlas04/inputs.json) cover compressed and raw files.
[compose.py](compose.py) can regenerate the proofs with `--save NEW_DIR`.
For a full rerun use a fresh work cache and a Linux user cgroup v2 session.
Run each [ablate.py](ablate.py) job ID 0–199 and each [seeds.py](seeds.py)
job ID 0–15 once. For example, the following serial version is conservative
about resources. It writes results to new files outside the archive.

```sh
bounded() {
    systemd-run --user --scope -q -p OOMPolicy=continue -p MemoryMax=1800000000 -p MemorySwapMax=0 -- nice -n 15 "$@"
}
for i in $(seq 0 199); do bounded python3 -m np.benchmarks.atlas06.ablate "$i" || exit 1; done
python3 -m np.benchmarks.atlas06.ablate collect > repeat.json
for i in $(seq 0 15); do bounded python3 -m np.benchmarks.atlas06.seeds "$i" || exit 1; done
python3 -m np.benchmarks.atlas06.seeds collect > repeat-seeds.json
```
