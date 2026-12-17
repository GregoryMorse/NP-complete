# Frozen 2025 Main Track comparison

The candidate is [Atlas SAT 0.2 at 2efba2d](https://github.com/GregoryMorse/NP-complete/tree/2efba2d3e461c42bc903ab22c94e60e9e63979df/np/native_sat).
For a fresh timed run use [the frozen benchmark tree at 0522d5e](https://github.com/GregoryMorse/NP-complete/tree/0522d5ee79408b1051bb973bc8c72375a919acb9).
The timed runner deliberately rejects later solver sources. The archived
records can still be checked offline on the current branch.

## Findings

**Atlas 0.2, Atlas plain and CaDiCaL verified the same 20 of 120 trials.**
That covers eight distinct inputs. Atlas used the CDCL path on all 20.
Atlas and plain reported identical decision and conflict counts on every
joint solve and identical proof hashes on the three UNSAT trials. Atlas
was faster on six of the 20 and took 1.90 s more in total. The structural
methods produced no additional solves here. We have no path counters for
the timed-out searches.

[Full tables by family, solver pair and seed](RESULTS.md) ·
[Windows records](results.json) · [Linux memory study](MEMORY.md)

Kissat verified 21 trials and AE-Kissat-MAB verified 18. The small
difference in totals hides complementary solves. Atlas alone verified
six trials against Kissat, five on `fixed-shape-random`. Kissat alone
verified seven against Atlas, three on `graceful-production`. Together
their verified outputs cover 27 of 120 input-seed pairs. That union uses
both engines' full budgets. It does not measure a 30 s portfolio.
CaDiCaL had the lowest total PAR-2, only 0.41 s ahead of Kissat over all
120 trials. The 40 inputs and three repeated seeds cannot establish a
general speed ranking.

The 600 records include 82 checked models, nine accepted LRAT proofs and
eight accepted DRAT proofs. There were 409 solver timeouts and 91 process
errors. Of the errors, 88 reported allocation failures and three plain
workers exited with `0xc00000fd` and no diagnostic. All 61 above-cap peak
readings were on errors. One more trial (134) incurred the full penalty
when AE-Kissat-MAB's 637,731,549-byte DRAT proof exceeded the independent
300 s check deadline. No claim with incomplete checking received credit.

The [protocol commit](https://github.com/GregoryMorse/NP-complete/tree/74ac614668250e158265f8dae039ebf7f59699b8/np/benchmarks/blind25)
precedes publication of the results. The native source and binary hashes
matched the 0.2 pilot. The SHA-256 of the completed Windows record is
`49d5434e55a14efea96fb85f1c9ca9fd4de5b79d034c1267605b8ab32060de41`.

```sh
python -B -m np.benchmarks.blind25.report --verify np/benchmarks/blind25
python -B -m unittest np.benchmarks.blind25.test_panel
```

## Panel

[selection.json](selection.json) is a byte-for-byte copy of the predeclared
panel from the independent audit. Its SHA-256 is
`9b5cfaac2d18c77751d4abce899e40f67ef091b8979ed2e2c73c75159232eb52`.
It has 40 distinct GBD IDs and 40 distinct isohashes, two inputs in each of
20 families outside the original twelve-family pilot. Each family has one
expected verdict, with ten SAT families and ten UNSAT families. The labels
are public. Blind here means the candidate was frozen before evaluation.
The inputs and labels were never a secret test set.

[inputs.json](inputs.json) locks both the downloaded XZ archive and unmodified
DIMACS bytes for each [GBD Main Track input](https://benchmark-database.de/?context=cnf&track=main_2025).
The archive cache and expanded inputs take 3.64 GB together. Downloads, third-party
source trees, binaries and proof traces stay under ignored paths. Only the GBD
identifier is used to locate a case. No label, family, original filename or
metadata is passed as a solver flag.

## Five engines

| Engine | Source | Configuration | UNSAT checker |
| --- | --- | --- | --- |
| CaDiCaL | [3.1.0](https://github.com/arminbiere/cadical/tree/rel-3.1.0) | CLI with all model literals | LRAT |
| Atlas plain | [0.2](../../native_sat/) | Same executable with structural methods off | LRAT |
| Atlas | [0.2](../../native_sat/) | Default structural methods | LRAT |
| Kissat | [4.0.4](https://github.com/arminbiere/kissat/releases/tag/rel-4.0.4) | Upstream source | DRAT |
| AE-Kissat-MAB | [Official 2025 Main Track archive](https://satcompetition.github.io/2025/downloads/solvers/main/AE_kissat2025_MAB.tar.xz) | 2025 entrant based on Kissat 4.0.2 | DRAT |

The audit named four engines. The fifth is the additional archived entrant
requested for this comparison. The Windows builds use GCC 16.1.0 in MSYS2 UCRT64.
The C solvers use GCC and the C++ solvers use G++ with the same optimization
level `-O2`. [build.py](build.py) compiles only digest-pinned source files.
It ignores packaged executables and does not run archive shell scripts.
The native Windows builds disable the POSIX alarm facility. All time limits
are external. Both Kissat builds enable runtime options for `--seed` and
compile with `QUIET`. The entrant's supplied competition build would disable
runtime options and use its default optimization level. This comparison
therefore uses a seeded source build of the entrant.

The public [2025 competition archive](https://satcompetition.github.io/2025/downloads.html)
is the source of the problems and entrant. This shorter, memory-constrained
Windows comparison has its own scoring and cannot reproduce an official ranking.

## Protocol

- Each round uses one seed from 0, 1 and 2. A dedicated Python RNG seeded
  from the first 16 hex digits of the selection digest permutes inputs within
  rounds and independently shuffles the five engines for each input and seed.
  [run.py](run.py) records the exact 600-step schedule digest before timing.
- Only one solver runs at a time. Each [worker](trial.py) uses a fresh
  Windows Job Object with a 1,800,000,000-byte commit cap. The solve peak
  includes the worker and solver. The overall peak also covers the verifier.
  These are peak committed bytes, not task-manager working sets.
- The driver times process start through exit, including reading uncompressed
  DIMACS and emitting a model or text proof. Checksums, decompression,
  worker setup and independent checking are outside the 30-second budget.
  Each engine receives the same original clauses and seed. Text LRAT and
  text DRAT have different costs and sizes.
- A SAT result must provide a complete, consistent assignment satisfying every
  original clause. UNSAT must pass the pinned
  [lrat-check or DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)
  on the original CNF. External proof checking has a separate 300-second
  deadline. Successful traces are discarded after hashing. Exceptional
  verification failures retain local diagnostics.
- The runner checks public labels only after independent verification. An
  inconsistent verified answer stops the run. Timeout, unknown, errors
  and unverified outcomes receive no credit and cost 60 s in PAR-2. The
  driver records the actual exit code and peak memory without inferring
  an out-of-memory event solely from a nonzero exit.
- A paired win is a verified answer when the other engine did not verify
  the same input and seed. Timing comparisons are separate for pairs where
  both verified. The report retains individual trials, means and totals,
  and breakdowns by seed and family. Repeated seeds share the same 40 inputs.

## Reproduction on Windows

Run these commands from the repository root with Python 3.14 and UCRT64.
The native build is only needed if the 0.2 executables are absent. A rebuild
can change executable hashes through compiler and linker metadata. The
environment record states whether the original hashes matched.

```powershell
python -B -m np.native_sat.build --fetch
python -B -m np.benchmarks.blind25.build --fetch
python -B -m np.benchmarks.blind25.data --fetch
python -B -m np.benchmarks.blind25.run
python -B -m np.benchmarks.blind25.report
python -B -m np.benchmarks.blind25.report --publish np/tmp/blind25/report
python -B -m np.benchmarks.blind25.report --verify np/tmp/blind25/report
python -B -m unittest np.benchmarks.blind25.test_panel
```

The runner checkpoints after each trial in `np/tmp/blind25/evaluation`.
Rerun the same command after interruption. A process lock prevents concurrent
runs. Changes to source hashes, binaries, protocol or machine configuration
invalidate resume. Use an empty `--directory` for a new run and pass the
same directory to the reporter. Publishing requires every scheduled result.
The offline report check recomputes scores and validates the recorded
evidence. To independently replay the temporary certificates, rerun the solvers.

## Separate Linux memory comparison

The [results and interpretation](MEMORY.md) cover all 270 server trials.
Raising the cap removed 84 kernel OOM kills. Only 24 became verified solves.

[The memory driver](memory_study.py) tests whether the allocation failures
seen during the Windows run persist at higher memory limits. This follow-up
was designed after observing some Windows results. It covers **all nine**
inputs of at least 100,000,000 uncompressed bytes, regardless of verdict or
which engines failed. It does not change the original panel scores.

The Linux host has 128 logical CPUs and about 251 GiB of RAM. The build used
GCC and G++ 11.5.0 and Python 3.12.7. Each of six low-priority workers uses a
different physical core. For each of the 135 input, seed and engine triples,
the same core runs both budgets in pseudorandom order. Every trial runs in
a fresh cgroup with swap disabled. Six simultaneous 12 GB limits total
72 GB. The driver checks available memory, free space and load before each
launch. Its capacity guard requires at least twice the maximum worker budget
plus controller headroom. It pauses launches when the host is busy.

Both runs in each pair use the same commands, 30 s solver limit and
verification procedure as the Windows study. The comparison isolates the
budget within this Linux setup. It cannot isolate the effect of memory by
comparing across operating systems. Linux `memory.peak` includes charged
file cache and kernel memory. The records also include the largest child
RSS across solving and checking, the actual page-rounded limit, and the
kernel's OOM kill count. Parallelism, file caching and host load can affect
the measurements.

Reproduce on an idle Linux host with cgroup v2, user systemd scopes, GCC,
G++ and Python 3.12. The driver fetches only the nine locked inputs and
resumes from checkpoints under `np/tmp/blind25/memory-pairs/`.

```sh
python3 -B -m np.native_sat.build --fetch
python3 -B -m np.benchmarks.blind25.build --fetch
systemd-run --user --scope -p MemoryMax=2G -p MemorySwapMax=0 -- nice -n 10 python3 -B -m np.benchmarks.blind25.memory_study
python3 -B -m np.benchmarks.blind25.memory_study --verify np/tmp/blind25/memory-pairs/linux.json
```

The first server launch wrote no scored records. It exposed both an event
parser error and the scope's default behavior of stopping the recorder on
a solver OOM kill. The full run started afresh with line-based event parsing
and `OOMPolicy=continue` for the recorder. The solver limits stayed in force.
The Windows reporter also gained a diagnostic fix during the run. It now
accepts above-cap peak measurements on uncredited trials so it can retain
the original OS counters. It still rejects any credited result above the cap.
