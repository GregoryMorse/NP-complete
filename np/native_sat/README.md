# Atlas SAT 0.1

Atlas reads ordinary DIMACS, proposes models from recovered parity structure,
looks for certifiable assignment bottlenecks, then runs [CaDiCaL 3.1.0](https://github.com/arminbiere/cadical/tree/rel-3.1.0)
with optional live branching suggestions. It is a hybrid research solver. The CDCL
engine is upstream CaDiCaL. The new C++ code implements the structural algorithms,
the callback, parsing, model validation and proof dispatch.

**What worked** · Twelve extra verified solves on five selected SATLIB families.
The gains came entirely from noisy parity and pigeonhole formulas.
**What remains** · The twelve-instance 2025 Main Track pilot tied at two solves.
The most promising follow-up is translating a checked parity contradiction
on one of the ten timeouts into a standard proof. See the [independent audit brief](AUDIT.md).

## Run it

From the repository root, use Python 3.11+ and a recent GCC/G++ with C++17.
Tested on Windows 11 with Python 3.14.5 and MSYS2 UCRT64 GCC 16.1.0.
On Windows use UCRT64 on PATH or the default MSYS2 install. The non-Windows
build path is untested. No Python packages are needed for the native build.

```powershell
python -B -m np.native_sat.build --fetch
.\np\tmp\native-sat-v1\atlas-sat.exe --version
"p cnf 3 2`n1 2 0`n-2 3 0" | .\np\tmp\native-sat-v1\atlas-sat.exe -
.\np\tmp\native-sat-v1\atlas-sat.exe instance.cnf answer.drat
.\np\tmp\native-sat-v1\drat-trim.exe instance.cnf answer.drat
```

The first invocation fetches digest-pinned upstream sources. Later builds can
omit `--fetch`. Use a fresh proof filename. Only run the last command after
an UNSAT result. SAT exits 10 and prints a complete model, UNSAT exits 20,
UNKNOWN exits 0 and input or I/O errors exit 1. Discard any proof after a
SAT result, timeout or failure. Direct invocations have no external deadline
or job limit. Use the benchmark driver for bounded runs.

`--no-affine`, `--no-hall` and `--no-guide` disable individual methods.
`--plain` disables all three while preserving the Atlas parser and model checks.
`--seed=N` controls both the information-set sampler and CaDiCaL. The
`c path` line reports which method returned the answer, work counts and CDCL
statistics. The [older Python frontend](../COMPETITIVE_SAT.md) has its own
optional passes. They do not all run inside this binary.

## Reproduce the comparisons

```powershell
python -B -m np.native_sat.public --fetch
python -B -m np.native_sat.bench --suite satlib --timeout 2 --out np/tmp/satlib.json
python -B -m np.native_sat.bench --suite main2025 --timeout 5 --engines cadical atlas --out np/tmp/main2025.json
python -B -m np.native_sat.bench --only flat75 --engines plain no-guide atlas --seed 1 --out np/tmp/guide.json
python -B -m np.tools.benchmark_atlas_generalization
python -B -m np.tools.check_parity_graph
python -B -m unittest np.tests.test_native_sat np.tests.test_competitive_sat np.tests.test_matching_sat np.tests.test_structural np.tests.test_arithmetic_circuits
```

The two research tools refresh their respective tracked JSON reports. Tests
run offline. Native tests skip when the solver or checker is absent. Build
first for full coverage. The [tests](../tests/test_native_sat.py) include
every subset of the eight full sign patterns on three variables, random tiny
instances checked by enumeration, malformed DIMACS, proof tampering,
independent RUP replay, sparse and signed Hall sets, and a missing mutex
that restores satisfiability.

### Public inputs and results

The [manifest](public.json) locks archives and individual downloads by SHA-256.
The five complete [SATLIB archives](https://www.cs.ubc.ca/~hoos/SATLIB/benchm.html)
were chosen for structured cases and controls. The 2025 pilot uses one
CNF per chosen family from the [Main Track archive](https://benchmark-database.de/?context=cnf&track=main_2025)
linked by the [competition](https://satcompetition.github.io/2025/downloads.html).
Selection used ascending GBD IDs within the chosen families before timing.
The sample is deliberately small. Neither suite estimates a full competition ranking.

| Suite | Limit | CaDiCaL CLI | Atlas plain | Atlas | Atlas SAT / UNSAT |
| --- | ---: | ---: | ---: | ---: | ---: |
| [SATLIB](../results/atlas-sat-satlib.json) | 2 s | 180/192 | 180/192 | 192/192 | 153 / 39 |
| PARITY | 2 s | 20/30 | 20/30 | 30/30 | 30 / 0 |
| PHOLE | 2 s | 3/5 | 3/5 | 5/5 | 0 / 5 |
| Flat75 | 2 s | 100/100 | 100/100 | 100/100 | 100 / 0 |
| JNH | 2 s | 50/50 | 50/50 | 50/50 | 16 / 34 |
| Blocks World | 2 s | 7/7 | 7/7 | 7/7 | 7 / 0 |
| [2025 Main Track pilot](../results/atlas-sat-main2025.json) | 5 s | 2/12 | — | 2/12 | 1 / 1 |

The first row totals the five rows below it. On the ten PAR32 cases Atlas
returned checked models in 0.021–0.046 s each. Both controls timed out on
all ten. The 32 refers to the dimension of a [noisy parity learning problem](https://www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/DIMACS/PARITY/descr.html).
These results tell us nothing about the runtime of SHA-256 or factorization.

Summed wall-clock PAR-2 charges twice the limit for any timeout or unknown.
SATLIB totals were 55.744 s for the CaDiCaL CLI, 55.656 s plain and 6.260 s Atlas.
The modern pilot took 100.076 s for the CLI and 100.184 s for Atlas by the
same metric. Both solved scheduling and p-center. Eight of twelve inputs exceed
both native recognition size caps. The remaining ten timeouts across the pilot
stay in the score. The penalties dominate these totals. A ratio of penalties
would be misleading as a per-instance speedup.

[Generalization checks](../results/atlas-sat-robustness.json) use a 2 s limit.
All 40 signed permutations with shuffled clauses and literals verified (30 PARITY,
five PHOLE, five Flat75). They reuse the original content. The [independent generator](../testing/solver_cases.py)
plants a solution in twice as many noisy parity observations as coordinates,
with a different ripple counter and a fresh signed renaming.

| Split | Seeds | Atlas at widths 16 / 32 / 40 | CaDiCaL at widths 16 / 32 / 40 |
| --- | --- | --- | --- |
| Development | 7401–7406 | 6 / 5 / 6 | 6 / 0 / 0 |
| Held-out seeds | 9101–9106 | 6 / 5 / 5 | 6 / 0 / 0 |

Each column has six instances per width, with 3, 7 and 9 planted errors.
We changed recognition after seeing the development cases and froze it before
the second split. The holdout shares the generator, and all 36 instances
are satisfiable. The next evaluation needs unseen families and UNSAT controls.

### Measurement contract

One Windows 11 laptop, Intel Core i9-14900HX, one solver process at a time,
one trial per public instance and engine, seed 0. Order is shuffled for
each public instance. Generated runs alternate engine order and use the case
seed. No tuning to filenames or input hashes. The build reuses identical
core objects for Atlas and the reference CLI. [Build pins and Windows patches](build.py)
cover the LLP64 walk layout and POSIX alarm guards. Both use the same
optimization and ABI flags. The older 3.0.0 runs elsewhere in this repo are historical.

The [runner](bench.py) times process startup, parsing, recognition, solving,
model output or text DRAT generation and exit. It independently checks a full
SAT assignment against the original clauses or replays UNSAT with pinned
[DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985).
Verification time is separate. Invalid results abort the experiment.
Proofs are temporary. Reports contain input and binary hashes, per-run times,
proof lengths and validation outcomes. Binary hashes can change on relink.
The build and experiments enforce 1,800,000,000 bytes for the Windows job,
or an address-space limit per process on POSIX. Peak job usage was 95.2 MB
on SATLIB and 712.6 MB on the competition pilot.

## Why the algorithms can safely coexist

1. **Affine proposals** · [C++](affine.cpp) and [Python](../preprocessing/affine.py)
   recover complete forbidden sign classes of arity at most three. High-incidence
   variables provide candidate coordinates, excluding explicit constants.
   Propagation expresses downstream variables as linear forms with a bias.
   At the interface with other clauses, a low-incidence variable in one binary
   clause suggests a *soft* observation. Prefer leaves of the induced XOR
   network to avoid selecting intermediate counter sums. Solve shuffled
   independent subsystems over GF(2), rank candidate words by disagreement,
   and try unit propagation on promising ones. A candidate only wins when
   it satisfies **every original clause**. No deductions survive failure.
   Limits include 30,000 variables, 100,000 clauses, 64 coordinates, 512
   observations and at most 4,096 sampled words. Compare the
   [minimal disagreement problem](https://www.cis.upenn.edu/~mkearns/papers/CrawfordKearnsSchapire.pdf).
2. **Hall refutations** · [Domain recovery](domains.cpp) finds disjoint clauses
   as rows of choices. A column is a clique of explicit binary exclusions
   with at most one literal per row. Every satisfying assignment induces
   a matching by picking one true choice from each row. Failed augmentation
   exposes one more row than neighboring columns. Greedy partitioning may
   miss a conflict. Only a witnessed deficit returns UNSAT. The certificate
   below handles at most 12 columns.
3. **Live domain decisions** · On sufficiently dense exact-one structure,
   the [IPASIR-UP](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2023.8)
   callback tracks assignments and backtracking. It picks a narrow residual
   row, breaks ties by residual degree and tries a low-impact value. It only
   suggests decisions. Observing variables can restrict simplification, even
   after the scan budget expires. On Flat75 conflicts fell from 2,352 plain
   to 696, while aggregate wall time rose from 2.61 to 2.66 seconds. Live
   guidance still needs a cost model. Both domain passes skip above 12,000
   variables or 90,000 clauses.

### A checkable Hall certificate

Number the deficient rows from 0 to n with n available columns. For every
nonempty subset S of j columns and every choice x of row j in S, emit

```text
¬x OR (all choices outside S in rows 0 through j−1)
```

Negating this clause forces x. Earlier rows must stay inside S and cannot
use the column of x. The previous subset for S minus that column already
excludes every surviving choice in row j−1 by unit propagation. For j = 1
the first row is already empty under the assumptions. Thus each addition
passes reverse unit propagation (RUP). Numeric mask order puts every
proper subset first. The full set gives units against all choices of the
last row. Finish with the empty clause.

On a complete rectangle, summing j over all subsets gives
**n × 2^(n−1) + 1** proof additions including the final contradiction.
On hole10 the trace has 5,121 additions and 401,649 bytes. This is a bounded
proof method over the original variables. See also [shorter proof strategies
for pigeonhole formulas](https://arxiv.org/abs/2207.11284). No minimum is claimed.

### A separate graph experiment

After the pilot, the [Python parity graph solver](../preprocessing/parity_graph.py)
revisited the Tseitin timeout (150,000 variables and 400,000 clauses).
It treats variables occurring in two equations as graph edges. Edges occurring
only once meet a free vertex. A spanning tree solves the equations from
leaves to root. Odd charge in a closed component is a contradiction by the
[classical component criterion](https://eccc.weizmann.ac.il/report/2024/128/revision/1/download/#page=14).

The [diagnostic run](../results/atlas-sat-parity-graph.json) found 100,000
equations and 49,941 odd charges. All variables cancel, leaving 0 = 1.
Parsing and solving took 3.23 s in Python. A separate checker took 1.68 s
to read the in-memory proof, reconstruct every forbidden valuation from
original clauses and replay the sum. Timings exclude archive access, proof
serialization and disk writes. The [tool](../tools/check_parity_graph.py)
writes `np/tmp/tseitin.xor` with sorted variable IDs followed by one RHS bit
per line. This custom certificate is outside the native benchmark and earns
no DRAT credit. A promising next step is [proof generation for parity reasoning](https://www.cs.cmu.edu/~bryant/pubdir/pos22.pdf).
