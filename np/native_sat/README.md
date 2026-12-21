# Atlas SAT

[Study 46](../benchmarks/atlas46/README.md) refutes both retired
multiplier miters on their original clauses. A column proof equates
carry counts even when the two circuits use different adder trees.
The radix-4 case needs additional sign corrections. Both compilers
remain offline and use the known circuit layouts.

[Study 45](../benchmarks/atlas45/README.md) tests signed wire
substitution and bounded adder-column normalization on retired
verification inputs. Both remain offline after zero incremental
verified solves. CaDiCaL target mode 2 gained two and lost three
paired UNSAT trials. Backend defaults remain unchanged.

[Atlas 3.6 development](../benchmarks/atlas44/README.md) restores
disjoint eliminated choices before Hall contraction. On the retired
php12e12 input, the frontend emitted 6,196 checked LRAT additions
in 4.55 ms median. The [circuit census and SAT option trials](../benchmarks/atlas44/RESULTS.md)
remain offline. Backend defaults are unchanged.

[Atlas 3.5.2](../benchmarks/atlas43/README.md) fixes a choice-cycle
crash found during a longer discovery test. The controller now allows
5 s total for a committed proof while keeping discovery at 100 ms.
In the [seven-year workload sample](../benchmarks/atlas43/RESULTS.md)
the frozen 3.5.1 frontend with the new controller verified 40/120
with each of three backends, covering 49 distinct inputs between them.
A separate 3.5.2 frontend replay preserved all 14 structural decisions.
[Explore the family breakdown offline](../benchmarks/atlas43/pareto.html).

[Atlas 3.5 and 3.5.1](../benchmarks/atlas41/README.md) use folded
clique slots for exact counts and forward sequential counters. The
3.5 frontend closed 32/32 retired exact-count UNSAT neighbors and
22/32 re-encodings. Sparse input recovery in 3.5.1 closed all 32
re-encodings on replay. The 64 SAT controls stayed undecided.
On [32 fresh competition inputs](../benchmarks/atlas42/README.md)
the frozen 3.4 and 3.5 frontends verified the same 11 proofs.

[Atlas 3.4](../benchmarks/atlas39/README.md) adds conditional clique
partitions to the exact-count frontend. Component branching followed
by one shared Hall proof closed two more retired independent-set cases
in 217-223 ms. On [32 new synthetic graphs](../benchmarks/atlas40/README.md)
the frontend verified 30 UNSAT neighbors versus 8 on 3.3. Both versions
left all 32 SAT controls for the backend.

[Atlas 3.3](../benchmarks/atlas37/README.md) recovers signed exact-count
state machines, checks a clique partition and emits a shared rank proof
on the default frontend path. The retired focus panel rose from 16 to
19 verified decisions out of 29. On the [four remaining independent-set
inputs](../benchmarks/atlas38/README.md) both versions scored 0/4.
Integer witnesses rule out this type of partition on all four.

[Atlas 3.2 development results](../benchmarks/atlas36/README.md)
cover proof completion and the 64-demand activation Hall boundary.
On the retired 29-case focus panel the frontend verified 16 cases
versus 15 on frozen 3.1. A separate offline experiment refuted
three independent-set inputs with supplied clique partitions.
That experiment required an external partition in 3.2.

[Atlas 3.1 held-out evaluation](../benchmarks/atlas35/README.md)
compares the frozen release with 3.0 and three stock engines.
Across 29 targeted inputs the new frontend added four verified
solves per backend. Neither version made a structural decision
on the 32 broad inputs. The release includes signed unpadded
counter recovery, separately validated on [counter controls](../benchmarks/atlas35/profile.json).

[Atlas 3.1 development results](../benchmarks/atlas34/README.md)
cover address transport for rectangular Hall, omission ranks in
sequential counters, and binary demands in sparse choice problems.
The frontend verified 13/18 retired inputs against 5/18 for frozen
3.0. Two support budget checks cut wasted grants on four GI misses
from 12 to 6. These results exclude CDCL fallback.

[Atlas 3.0 held-out results](../benchmarks/atlas33/README.md)
compare frozen 3.0, 2.7 and three stock engines on 54 inputs.
The releases tied on solved inputs with each backend. All 12
dense support extensions ended without a frontend answer.
The binary extension never fired.

[Matched pocket-clause experiment](../benchmarks/atlas32/README.md)
tested the three saved prefixes under four seeds at 60 and 300 seconds.
No treatment added verified solves over its unchanged controls.
Clause injection stays offline.

[Small-boundary projection study](../benchmarks/atlas31/README.md)
compares 25 retired inputs before and after one stock preprocessing
round. The offline scanner produced three replayable proof prefixes.
It is experimental. The controller now grants a total of 600 ms to
sampled binary-choice candidates and 6 s to dense support candidates,
bounded by the solver deadline. Use `--binary-ms 0 --support-ms 0`
to disable the two new windows.

[Atlas 3.0 experiments](../benchmarks/atlas30/README.md) add opt-in
`--width=W` bucket elimination, a planar separator planner and an
uncapped [Python reference](bucket.py). The frontend also solves four
retired 2.7 cases with independently checked structural proofs under
an eight-second budget. The report separates these experiments from
held-out results and gives the limits and reproduction commands.

[Held-out 2.7 evaluation](../benchmarks/atlas29/README.md) covers
357 trials. With CaDiCaL, 2.7 tied 2.5 on the broad sample (7/32)
and rose from 5/15 to 10/15 on puzzles and packing. All six scored
sliding puzzles closed before CDCL. The study also includes separate
post-score replay scripts and a checker for the saved SAT models.

[Atlas 2.7](../benchmarks/atlas28/README.md) compiles additive
transport bounds into checked Hall refutations. On the retired
33-step puzzle, the frontend proved UNSAT in 0.580 s with 1.031 s
LRAT replay. Use `--no-planning` to disable the planning family.
The separate wire-equivalence study reduced import memory on a
linked-list check but gained no solves. It remains offline.

[Atlas 2.6](../benchmarks/atlas27/README.md) adds two bounded SAT
searches. Guarded permutations can use additive token distances before
the planning meet search. Binary-heavy formulas can use optional window
placements before the ordered packing scan. Both paths validate complete
models against the original CNF. Disable the respective families with
`--no-planning` and `--no-packing`. The two new SAT models come from
retired inputs. Version 2.6 returned UNKNOWN on the 33-step instance
whose lower bound became the basis for the 2.7 proof.

[Atlas 2.5 held-out comparison](../benchmarks/atlas26/README.md)
covers 32 new instances, three matched backends and 288 trials.
With CaDiCaL, 2.5 verified 17 cases, 2.0 verified 12 and stock
verified 10. The five additional solves used structural UNSAT proofs.
See the [paired results and screening costs](../benchmarks/atlas26/RESULTS.md).

[Atlas 2.5](../benchmarks/atlas25/README.md) adds a certified
ordered packing pass for aligned demands with tight changeover gaps.
Use `--no-packing` for the previous behavior. Verified transport chains
can use up to three seconds total within the controller's overall limit.
Use `--planning-ms 0` in `route.py` to disable the transport window.

[Atlas 2.4](../benchmarks/atlas24/README.md) adds two bounded transition
searches to `atlas-front`. Both models pass original-clause checks.
Small disjoint meets can emit pure RUP proofs. Use `--no-planning`
to disable the searches. A wider clique-Hall scan independently closes
the Petri-net coloring case. The separate Cube driver now offers binary
LRAT with replay via `--binary path/to/atlas-decode`.

The [2.3 planning experiment](../benchmarks/atlas23/README.md)
produced independently checked LRAT refutations of both retired
17-turn Cube cases. It runs separately from the default frontend.
See the [replay instructions](../benchmarks/atlas23/README.md#reproduction)
to generate and check the proofs.

[Atlas 2.2](../benchmarks/atlas22/README.md) extends implication-path
discovery to component Hall, clique Hall and finite-field rows. On
constructed cases it produced 21 checked LRAT proofs and 15 verified
models. Both previous matching certificates are unchanged. The separate
Cube planning study explains two failed phase budgets. Atlas still
reports UNKNOWN on those inputs.

[Atlas 2.1](../benchmarks/atlas21/README.md) derives missing exclusions
from signed implication paths. This closed the retired 19-to-18 matching
case in 7.84 ms plus 9.64 ms for LRAT replay. The new odd-component
compiler has constructed tests. Use `--no-discovery` in the standalone
frontend or `atlas-sat --frontend` for the ablation.

[Atlas 2.0](../benchmarks/atlas20/BINARY_HALL.md) decodes direct and
difference-witness binary all-different encodings into certified Hall
proofs. The retired 23-to-22 binary pigeonhole example took 12.07 ms
plus 41.25 ms for independent checking. In the [17-case
pilot](../benchmarks/atlas20/panel/RESULTS.md), all three frontend
versions solved the same seven inputs with a fixed CaDiCaL backend.

[Live search](../benchmarks/atlas20/LIVE.md) remains opt-in. The experimental `atlas-live` driver imports learned units
and binary clauses and can return checked Hall and graph-parity clauses
under signed decision prefixes. Its small controls passed. It added no
verified solves in the short retired eight-case probe. A separate
[choice study](../benchmarks/atlas20/CHOICE.md) verified 21 guarded
clauses on one graph. The proofs used only input premises.

[The first Atlas 2.0 study](../benchmarks/atlas20/README.md) adds signed
exclusion-component matching to the automatic frontend. It refuted
all 20 retired interval-matching cases in 19–98 ms each with independent
LRAT replay. The same study measures checker and memory limits on two
hash table safety cases. All three [previously unused interval
submissions](../benchmarks/atlas20/CHOICE.md) closed in 24–84 ms
by median time per instance. The comparison covers one family.

[Atlas 1.3](../benchmarks/atlas13/README.md) adds guarded Hall proofs for
circular packing, a sequential counter division rule and sparse modular
row ordering. The [805-trial evaluation](../benchmarks/atlas13/RESULTS.md)
found one paired gain over 1.2.1 at fixed CaDiCaL and no losses.

[Atlas 1.2](../benchmarks/atlas12/README.md) adds modular counting
certificates, streaming clique-colouring projection, grouped Hall
choices and propagation-certified capacity bounds. On a
[20-input pilot](../benchmarks/atlas12/RESULTS.md), 1.2 + CaDiCaL
verified 13 versus 11 for 1.1 + CaDiCaL. Count and exam scheduling
provided the two new proofs. Atlas + AE verified 14 and Atlas +
Kissat verified 13.

The [1.2.1 frontend](../benchmarks/atlas12/README.md#automatic-replay-in-121)
automatically checks small systems of units and complete ternary XOR
tables for a contradictory linear combination. The 1.2 scores stay frozen.

[Atlas 1.1](../benchmarks/atlas11/README.md) adds [streaming Hall
proofs and derived choice systems](PROOFS.md#atlas-11-certified-hall-reductions),
[local symmetry refinement](rewrite/README.md#atlas-11-local-refinement)
and direct model recovery for complete ternary XOR systems. The automatic
controller retains plain CaDiCaL as the default. Use `--backend ae` for
AE-Kissat-MAB on untouched inputs. Completed rewrites still use LRAT.
On [60 held-out inputs](../benchmarks/atlas11/RESULTS.md), Atlas 1.1
verified 21 with AE and 19 with CaDiCaL. Against the frozen 1.0
CaDiCaL configuration, clique-Hall accounted for all four extra solves.

[Atlas 1.0](../benchmarks/atlas10/README.md) adds [finite-domain
cover proofs, prime fields and mixed Boolean search](PROOFS.md#atlas-10-finite-domains)
and [individualization and refinement](rewrite/README.md#atlas-10-symmetry-proposals)
for signed block proposals. The [six-way comparison](../benchmarks/atlas10/RESULTS.md)
uses 80 held-out instances. Run the controller with
`python -m np.native_sat.rewrite.run input.cnf --mode auto`.
Select the untouched backend with `--backend cadical` (default),
`--backend cadical-factor`, `--backend kissat` or `--backend ae`.
Completed symmetry rewrites always use plain CaDiCaL with LRAT.
The separate native `atlas-sat` executable retains its existing default path.

[Atlas 0.9](../benchmarks/atlas09/README.md) adds [finite-field model
recovery and OR-to-parity proofs](PROOFS.md#finite-field-models-and-or-projection).
The automatic block search also handles colour subsets and overlapping
choice clauses. With the optional AE-Kissat-MAB fallback it verified
14/44 cases on the retired panel. This is a regression result.
Build the [controller and pinned references](../benchmarks/atlas08/README.md#reproduction),
then run

```sh
python -m np.native_sat.rewrite.run input.cnf --mode auto --backend ae --proof result.proof
```

The default fallback remains CaDiCaL. The controller checks structural
and rewritten refutations as LRAT, and untouched Kissat or AE
refutations as DRAT. The standalone `atlas-sat` binary remains separate.

The [0.8 controller](../benchmarks/atlas08/README.md) runs the standalone
structural frontend, then tries a [partial signed block sort](rewrite/CHAIN.md#adaptive-partial-selection)
before one uninterrupted CDCL call. A completed chain uses CaDiCaL for
LRAT. The [held-out comparison](../benchmarks/atlas08/RESULTS.md)
reports all 176 trials. The existing native `atlas-sat` entry point is
unchanged. To run the controller, use the [build instructions](../benchmarks/atlas08/README.md#reproduction)
and `python -m np.native_sat.rewrite.run input.cnf --mode auto`.

Atlas is a C++17 hybrid SAT solver built on [CaDiCaL 3.1.0](https://github.com/arminbiere/cadical/tree/rel-3.1.0).
It reads ordinary DIMACS, checks candidate solutions against the input,
and emits text LRAT or DRAT refutations. Python provides the benchmark
driver, generators, independent model checks and experimental algorithms.

The [0.7 signed block sorter](rewrite/CHAIN.md) is available separately
with `--mode chain`. Its [checked 50-block refutation](../benchmarks/atlas07/README.md)
solves a retired relativized pigeonhole input that previously timed out on
all five engines. The comparison used a five-second rewrite cap. The
standalone 0.5 frontend and solver defaults are unchanged.

**Atlas 0.5** adds [a standalone structural frontend](frontend.cpp),
complete width-4 through width-6 parity extraction, model reconstruction
from disjoint nonlinear coordinates, proofs for XOR-substituted orderings,
and sparse Hall proofs for two-incidence choices. The [targeted
study](../benchmarks/atlas05/README.md) includes all six checked
certificates, an exact count and a control for interrupting CDCL.
All inputs in this study were already known.

The [0.6 rewrite experiments](rewrite/README.md) add opt-in signed
symmetry comparisons and bounded clause factoring with LRAT and DRAT
handoff. The [20-family comparison](../benchmarks/atlas06/README.md)
found no net solve gain. The 0.5 defaults and the next blind panel
remain unchanged.

### Standalone structural frontend

The standalone binary builds without a CDCL dependency. It checks a
candidate model against the original input. Exit 20 still requires proof
replay. A miss returns UNKNOWN (exit 0) with an empty proof. The usual
integrated binary exposes the same mode through `--frontend`.

```sh
python -B -m np.native_sat.build --frontend-only
np/tmp/native-sat-v1/atlas-front --lrat input.cnf new.lrat
```

For a timed frontend followed by a single backend, build the native
tools and checkers first. Rebuild both on Windows for binary-safe DRAT.

```sh
python -B -m np.native_sat.build --fetch
python -B -m np.native_sat.build_backends --fetch
python -B -m np.native_sat.route input.cnf --backend kissat --front-ms 100 --seconds 60 --proof-prefix answer
```

The [driver](route.py) accepts `cadical` (default), `kissat`, `ae` or `none`.
Use `--front-ms 0` for backend alone. The process deadline covers startup,
parsing and proof generation. A timeout kills and reaps the child, then
discards the partial proof. On a miss or timeout the backend receives
the untouched original formula and remaining time. Failures of checking
or protocol abort. Verification time is separate. Use external memory limits.

The frontend always emits text LRAT. On backend fallback the default
`--proof-mode auto` uses binary LRAT for CaDiCaL when the decoder is
installed, or binary DRAT for Kissat and AE. The [proof
adapter](proof_io.py) gives Linux cache advice for completed 64 MiB
blocks where supported. Select `binary` to omit advice, `binary-drop`
to request binary output with advice, or `text` for the older format.
Published certificates use `.blrat`, `.bdrat`, `.lrat` or `.drat`. Allow
scratch space for a temporary text copy during binary LRAT checking.

The default 100 ms discovery window can extend to 5,000 ms total on
`c proof-ready` once an obstruction is established. Use `--proof-ms 0`
to disable that window. Candidate windows for planning, dense support
and binary choices remain independent. The largest applicable deadline
wins, limited by `--seconds`. To enforce a fixed 100 ms budget use
`--front-ms 100 --planning-ms 0 --support-ms 0 --binary-ms 0 --proof-ms 0`.
A marker never substitutes for the final model or checked proof.

The integrated CLI also accepts `--no-tables` to skip the new table and
incidence passes, `--resume-only` for the 256-conflict control without
structural scans, and `--checkpoint` for a flushed pre-search statistics line.

**The 0.3 input and search policy** addresses the memory pressure and
early scan overhead measured in the [0.2 blind panel](../benchmarks/blind25/README.md).
The [engineering regression](ENGINEERING.md) reuses known inputs.

The follow-up [graph census and model partition](../RESEARCH_RESULTS.md#rr129-a-model-partition-of-the-signed-double-edge-assignment-encoding)
explain why scanning the two graph-isomorphism inputs for explicit XOR
gates cannot solve them. A separate [Python prototype](../preprocessing/double_matching.py)
recovers a matching problem with a 2-SAT subproblem for each fixed
matching. It has no effect on the default solver.

**The 0.4 default** screens dense, regular-file CNFs for signed choice
rows before loading CDCL. It can finish the [shuffled CFI case](../research/neon/CFI_SUPPORT.md)
with a pure RUP proof or contract [projected parity tables](../research/neon/CRAFTED_GI.md)
via the [extension bridge](PROOFS.md#projected-parity-tables).
A miss discards the entire plan, including partial units and binaries.
The standalone research CLI still supports the earlier pure-RUP experiment.
Use `--no-support` to disable just this path. Stdin, `--stream`, `--no-graph`
and `--plain` also bypass it.

See the [frozen 0.4 evaluation](../benchmarks/atlas04/README.md) for the
paired ablation, fresh 60-family comparison and archived extension proof.

**First extra solve on the 0.2 pilot.** A graph argument that previously
needed a custom certificate now produces standard LRAT. On the 100,000-equation
Tseitin case, Atlas took **3.980 s** including parsing and proof output.
The pinned upstream `lrat-check` took a further **40.084 s**. The proof
contained 8,770,080 additions and occupied 630,386,223 bytes. Both solvers
received the same five-second solve budget. This is a development result
on a known timeout. The 40-instance panel has since been evaluated.

## Run it

From the repository root, use Python 3.11+ and a recent GCC/G++ with C++17.
Tested on Windows 11 with Python 3.14.5 and MSYS2 UCRT64 GCC 16.1.0. Use
UCRT64 on PATH or the default MSYS2 install. The 0.3 engineering study
also used Linux with GCC and G++ 11.5.0.

```powershell
python -B -m np.native_sat.build --fetch
.\np\tmp\native-sat-v1\atlas-sat.exe --version
"p cnf 3 2`n1 2 0`n-2 3 0" | .\np\tmp\native-sat-v1\atlas-sat.exe -
.\np\tmp\native-sat-v1\atlas-sat.exe --lrat instance.cnf answer.lrat
.\np\tmp\native-sat-v1\lrat-check.exe instance.cnf answer.lrat
```

Check a fresh proof only after exit 20 (UNSAT). Exit 10 prints a complete
SAT model, 0 means UNKNOWN and 1 reports an error. File paths for proofs
must be new. For text DRAT omit `--lrat` and use `drat-trim.exe`. The output
folder retains the old v1 name for compatibility. Rebuild before testing.
The command-line solver has no external time or memory limit. Use the driver
below for bounded experiments.

- `--stream` sends DIMACS literals directly to CaDiCaL. This is automatic
  for files over 150 MB or beyond the enabled detectors' size limits
  (at most 1.5 million clauses and one million variables). The model is
  checked by rewinding the input. Pipes and stdin use a temporary file.
  Keep the input file unchanged throughout a run.
- `--after=N` allows N conflicts before scanning. Zero scans immediately.
  The default is 256 on eligible inputs, except for at most 5,000 clauses,
  all-ternary graph candidates and explicit live guidance. These scan
  immediately. The structural passes use a flat literal buffer with clause
  offsets. They unpack rows only for a scan. The remaining buffer is released
  before unrestricted search. `--stream` bypasses this policy.
- `--match-phase` requests a delayed scan even on small inputs. If the
  warmup returns UNKNOWN, recover exact-one rows from a bounded traversal
  of the current clauses and use a complete matching to suggest polarities.
  The traversal can omit eliminated variables. These suggestions neither
  justify clauses nor constitute a solution. Incompatible with `--guide`,
  `--stream` and `--after=0`.
- `--parity-core` opts into [sparse elimination and incidence pairing](PROOFS.md#pairing-a-linear-contradiction)
  after a graph miss. This accepts recovered equations of arity at most
  three even when a variable occurs in more than two of them. It does
  not recover arbitrary implicit parity constraints. This experiment
  postdates the measured 0.3 build.
- `--plain` disables the structural passes. Individual switches are
  `--no-graph`, `--no-support`, `--no-affine` and `--no-hall`.
- `--phase` gives CDCL tentative polarities after an unsuccessful affine
  completion. These hints add no clauses and freeze no variables.
- `--guide` opts into live assignment-domain branching. Observing variables
  can restrict CaDiCaL simplification. The mixed effects in the audit are
  why this feature is now off by default.
- `--seed=N` controls the sampler and CDCL. The `c path` line reports
  the winning method and diagnostic counts.

## Reproduce the comparisons

```powershell
python -B -m np.native_sat.public --fetch
python -B -m np.native_sat.bench --suite main2025 --lrat --timeout 5 --engines cadical atlas --out np/tmp/main2025.json
python -B -m np.native_sat.bench --suite satlib --lrat --timeout 2 --out np/tmp/satlib.json
python -B -m np.tools.benchmark_atlas_v02 --replay --out np/tmp/controls.json
python -B -m unittest np.tests.test_native_sat np.tests.test_competitive_sat np.tests.test_matching_sat np.tests.test_structural np.tests.test_arithmetic_circuits
```

Once downloaded, cached inputs and builds work offline. Native tests skip
without the solver and both checkers. The [manifest](public.json) locks the
[public SATLIB archives](https://www.cs.ubc.ca/~hoos/SATLIB/benchm.html)
and the [2025 Main Track inputs](https://benchmark-database.de/?context=cnf&track=main_2025)
by hash. [build.py](build.py) checks source digests and commit IDs. It
compiles both CLIs against identical core objects. The pinned source copy
has Windows portability edits and a thin method exposing the same
`reserve_ids` call used by CaDiCaL's DIMACS parser. The API client must
reserve every original ID before adding clauses because an earlier unit
may simplify a later clause and generate proof steps during loading.

The [driver](bench.py) starts one solver process at a time in seeded shuffled
order on an Intel Core i9-14900HX. Public runs use seed 0. Wall time includes
startup, input, solving and proof or model output. Each accepted result
requires independent validation against the original input. The limit
excludes checking. Invalid certificates abort the run. PAR-2 charges twice
the solve limit for an unknown or timeout. Peak job usage on the modern
pilot was 743 MB under the 1.8 GB Windows job limit. Proofs are temporary.
Reports retain the hashes and byte counts.

## Historical 0.2 results and limitations

| Inputs | Solve limit | CaDiCaL CLI | Atlas plain | Atlas default |
| --- | ---: | ---: | ---: | ---: |
| [2025 Main Track pilot](../results/atlas-sat-v02-main2025.json) | 5 s | 2/12 | — | **3/12** |
| [Five SATLIB archives](../results/atlas-sat-v02-satlib.json) | 2 s | 180/192 | 180/192 | **192/192** |
| [Generated noisy parity](../results/atlas-sat-v02-controls.json) | 2 s | 0/18 | — | **18/18** |

Both engines solved scheduling and p-center on the modern pilot.
The single additional solve was the odd parity component. Nine cases
timed out for both. Summed PAR-2 was 94.196 s for Atlas and 100.089 s
for the CLI. There is also a cost on easy inputs. On p-center the CLI
took 50 ms against 195 ms for Atlas. These process timings include
recognition overhead and do not isolate the cost of each pass.

The SATLIB score includes 153 verified models and 39 verified refutations.
Ten additional solves came from PAR32 and two from PHOLE. Summed
PAR-2 was 6.755 s versus 57.037 s for the CLI and 56.576 s for Atlas plain.
This difference is concentrated in two families. The PAR32 family is a [noisy parity learning problem](https://www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/DIMACS/PARITY/descr.html).
Its dimension has no direct connection to SHA-256 performance.

The [controls](../tools/benchmark_atlas_v02.py) include six seeds per
counter, 24 coordinates and four planted errors. All three encodings
(ripple, Totalizer and Sinz) were development targets. On six
further cases with a residual clause that blocked direct completion,
`--phase` produced six verified models versus one for the default within
two seconds. The tests deliberately isolate this mechanism. Real-world
effectiveness is still unknown.
The five-component tests use 80 coordinates in aggregate. The
76 historical inputs are regression cases now. Atlas verified 73 of them including all
40 signed relabelings. Development seed 7402 at width 32 and former holdout
seeds 9103 at width 32 and 9105 at width 40 timed out.

All eleven Hall controls passed. At 50 columns, the LRAT run generated
301,702 proof additions in 3.752 s. Checking took another 4.902 s. The audit's sub-half-second prediction through 50 columns did not
hold here. A separate earlier experiment also exceeded 40 s in DRAT-trim
on the 50-column instance. No credit is given for an unchecked answer.

## What the audit changed

The [native regressions](../tests/test_native_sat.py) cover all six reported
issues. They concern proof hygiene and missed opportunities. The original
double empty clause was accepted by DRAT-trim. No incorrect decision was
needed to motivate any of these changes.

| Finding | Current behavior |
| --- | --- |
| Empty clause plus Hall deficit | Return immediately with a single justified empty clause. |
| Duplicate literals | Normalize the private affine copy before recovery and propagation. Original rows and proof numbering stay intact. |
| Counter-dependent signs | Pure crossing literals favor satisfaction. Mixed ripple interfaces favor the opposite value of the binary literal. Try both orientations and verify the full model. |
| A large Hall witness masks a small one | Keep searching for a small failed augmentation. Use grouped extensions beyond the small RUP regime. |
| A wide clause obscures narrower rows | Retry with narrower rows first on modest overlapping candidate sets. This remains a heuristic. |
| Unrelated high-incidence variable | Skip unsupported components when looking for a parity contradiction. A disjoint closed component can still refute the input. |

[Parity and Hall proofs](PROOFS.md) explain the two certificate methods,
the scope of their bounds, and prior work. The native affine algorithm
separates XOR components, excluding shared constants, and allocates up to
64 coordinates per component. It shares a limit of 8,192 trials. It checks
a 50 ms deadline between blocks of 64 trials. Recognition and finishing a block can
extend the elapsed time past this target. The [Python prototype](../preprocessing/affine.py)
keeps a single basis for readability. [Tests and generators](../testing/structure_cases.py)
exercise the boundaries. No new proof system, speed record, or priority claim
is implied.

## Historical 0.1 results

[Version 0.1](https://github.com/GregoryMorse/NP-complete/tree/4c50b86245fd0e0ece1dc7a1e95bf4fa3749065f/np/native_sat)
used text DRAT for the public runs. The [audit questions](AUDIT.md) refer
to that snapshot. Its reports remain available for the
[192 SATLIB inputs](../results/atlas-sat-satlib.json),
[twelve competition inputs](../results/atlas-sat-main2025.json),
[76 robustness controls](../results/atlas-sat-robustness.json) and
[custom graph proof](../results/atlas-sat-parity-graph.json).
The 0.2 comparisons use LRAT throughout. Timing differences between
versions include both proof format and solver changes.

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
On hole10 the historical trace had 5,121 additions and 401,649 bytes. This is a bounded
proof method over the original variables. See also [shorter proof strategies
for pigeonhole formulas](https://arxiv.org/abs/2207.11284). No minimum is claimed.
