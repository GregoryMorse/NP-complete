# Frozen 2025 Main Track comparison

The candidate is [Atlas SAT 0.2 at 2efba2d](https://github.com/GregoryMorse/NP-complete/tree/2efba2d3e461c42bc903ab22c94e60e9e63979df/np/native_sat).
All native solver files, the pilot manifest and prior results are unchanged.
This directory is a separate benchmark harness.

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
