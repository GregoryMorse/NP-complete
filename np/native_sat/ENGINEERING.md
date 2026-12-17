# Atlas 0.3 engineering regression

The [measured build is pinned at 641aebc](https://github.com/GregoryMorse/NP-complete/tree/641aebcba1aa5a40592d2d1a8721b3bb5fba2ccf/np/native_sat).
It predates the optional parity-core experiment.

**Streaming removed about 1.48 GB of peak cgroup memory on the largest
input.** Median wall time fell by 3.80 seconds. The delayed policy skipped
structural recognition on every `p-center` trial. This is a regression on
known inputs from the [pilot](public.json) and [blind25](../benchmarks/blind25/),
with no new blind ranking.

## Same-host comparisons

| Input | Runs per engine | Atlas 0.2 | Atlas 0.3 | CaDiCaL 3.1.0 | Peak GB in the same order |
| --- | ---: | ---: | ---: | ---: | --- |
| graceful-production 032941f… | 3 | 18.351 s | 14.553 s | 14.772 s | 5.916 / 4.438 / 4.456 |
| graceful-production 09befe1… | 3 | 9.978 s | 7.849 s | 8.029 s | 3.298 / 2.450 / 2.476 |
| p-center 1a936d4… | 5 | 20.566 ms | 10.566 ms | 11.312 ms | 0.023 / 0.020 / 0.020 |

Times are medians, including process startup and output. Peaks are maxima
of the solver-stage cgroup readings, including the Python worker and
charged cache. The high-budget SAT rows used 12 decimal GB and the small
UNSAT control used 1.8 GB. All 18 models passed an external original-input
check and all 15 refutations passed LRAT replay. The internal SAT reread
is timed. External checking is separate. All three builds used the same
compiler and CaDiCaL objects. These were fresh Linux builds. The earlier
Windows and Linux binaries and timing harnesses differ.

On 25,209,324 clauses (`032941f…`), Atlas 0.3 spent a median **8.51 s**
in input loading and solver setup, including clause transfer. The cumulative
timer through solving reached 12.34 s. The separate streamed model check
took 1.76 s. Both SAT inputs took zero decisions and zero conflicts. The
change includes a new parser, allocation policy and model check. These
measurements do not isolate their individual effects. Small timing differences
versus the CaDiCaL CLI need more repetitions.

On `p-center`, Atlas 0.3 reported one conflict, a 256-conflict budget and
zero structural scans on every trial. This is a same-host reduction from
20.6 to 10.6 ms. The older 195 ms observation was on Windows.

## Memory-limited cases

The [input lock](../benchmarks/blind25/inputs.json) has nine files of at
least 100 MB. At 1.8 GB, with seed zero and 30 s per solve, the 27 trials
produced **no verified solves**. Atlas 0.2 incurred nine kernel OOM kills.
Atlas 0.3 and CaDiCaL incurred eight apiece on exactly the same files.
Both reached the deadline on the remaining hardware-verification input
(`b27017c…`). Streaming removed one OOM relative to 0.2 in this matched
test. It did not recover an answer on that case. No conclusion about all
40 inputs, all three seeds, or other platforms follows.

## Proof control

The final control is the 100,000-equation cubic Tseitin input
(`41d1475…`). Atlas 0.3 stayed eager, emitting 8,770,080 LRAT additions
and 630,386,223 proof bytes in 1.894 s. Independent replay took 8.776 s.
It is the same proof size as the original 0.2 pilot. The host changed.

With delayed activation, a CDCL miss can hand off to a standalone
[original-clause proof](PROOFS.md#delayed-activation-in-03). Tests check
both proof formats on delayed Hall and parity successes and ordinary CDCL
resumption. The experimental `--match-phase` flag is off in these 61 trials.
A small test exercises 36 phase hints and independent proof replay.
This establishes a working interface. It gives no estimate of search gains.

## Reproduction

[Raw records](../results/atlas-sat-v03-engineering.json) ·
[Linux driver](../tools/benchmark_atlas_v03.py) ·
[Tests](../tests/test_native_sat.py)

On Linux with Python 3.12, GCC/G++ 11.5, cgroup v2 and user systemd scopes,
build [the 0.2 source](https://github.com/GregoryMorse/NP-complete/tree/0522d5ee79408b1051bb973bc8c72375a919acb9/np/native_sat)
first. Save its `atlas-sat` as `np/tmp/native-sat-v1/atlas02` in the
0.3 checkout. Build the measured 0.3 revision with the same toolchain.
The driver checks free capacity and uses the same six-core limits as
[the Linux memory study](../benchmarks/blind25/README.md#separate-linux-memory-comparison).
The short control and Tseitin run alone. On large files the three engines
run serially on one core per input and seed, in shuffled order. Up to six
such groups run concurrently. A separate scope caps each job and disables
swap. Checkpoints and the final record are under `np/tmp/blind25/atlas03/`.

```sh
python3 -B -m np.native_sat.build --fetch
systemd-run --user --scope -p MemoryMax=2G -p MemorySwapMax=0 -- nice -n 10 python3 -B -m np.tools.benchmark_atlas_v03
python3 -B -m unittest np.tests.test_native_sat
```

The original server record has SHA-256
`ddb67247ff72293edd8fd67dbed5999e75200129e252db3c5b1ade74e1bf4a76`.
