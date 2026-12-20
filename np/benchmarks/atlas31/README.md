# Atlas 3.0 follow-up | Small boundaries after preprocessing

**Measure on the simplified formula before spending a search budget.** A
degree-three elimination baseline left 76,526 multi-variable regions.
One actual CaDiCaL preprocessing round left 411. Of those, 375 admitted
exact replacements saving both clauses and literals. The most interesting
consequences beyond ordinary propagation came from cellular automata and
Hamiltonian cycle. Both families had zero selected regions on the original
formula after root propagation.

This is an offline study of [25 retired misses](../atlas29/RESULTS.md)
of **2.7 + CaDiCaL** on the 32-instance broad sample. The four targets
solved in the [next study](../atlas30/README.md) remain in the population.
All 25 input hashes were checked. No untouched evaluation was run.
The pocket scanner is experimental. Only the two conditional time windows
described below are enabled in the controller.

## What survives each baseline?

The [raw and degree-three census](compared.json) and the [stock residual
census](after.json) each rediscover regions from scratch. Sets need not be
nested. The middle column runs on the first column's formula. The right
column starts from the original CNF independently.

| Measurement | Root UP | UP + degree-three BVE | CaDiCaL 3.1.0, one round |
|---|---:|---:|---:|
| Instances with selected regions | 13 | 12 | 7 |
| Disjoint selected regions | 85,579 | 76,526 | 411 |
| Local UNSAT | 0 | 0 | 0 |
| Regions shrinking clauses and literals | 63,824 | 51,130 | 375 |
| Interior variables in shrinking regions | 550,054 | 361,058 | 2,468 |
| Potential clause savings | 1,248,305 | 736,607 | 7,924 |
| Potential literal savings | 2,688,161 | 1,480,748 | 20,395 |
| Distinct forced literals | 777 | 746 | 3 |
| Distinct projected binaries absent as explicit clauses | 277,313 | 260,700 | 2,036 |

UP means unit propagation. BVE means bounded variable elimination. Savings
are sums of exact local replacements, before possible cross-region
deduplication. No solver was given those replacements. On the CaDiCaL
outputs they cover just 2,468 of 2,830,697 active variables (0.087%).
There is no measured CDCL speedup from projection here.

* **Hypertree decomposition** had 328 regions after degree-three BVE.
  No chosen cover shrank both metrics. All 820 new binary implications
  followed by local propagation under their negations. Stock preprocessing
  left no qualifying regions.
* **Planning** had seven shrinking regions on 7df8389c, then one
  five-variable region on the stock residual. Its forced bit was already
  obtainable by failed-literal propagation. No regions were found on
  2aab943d. The separate solved planning case is outside this population.
* **Hardware verification** had 123 regions after UP. All disappeared
  with degree-three BVE. Hardware model checking had 634 after that
  baseline, but none after stock preprocessing.
* **Software verification** accounts for 72,940 of the 76,526 regions
  after simple elimination. Only 192 remain after stock preprocessing.
  The large initial total is dominated by three related inputs.
* **Hamiltonian cycle** 7f3b4902 changes in the other direction. Stock
  preprocessing exposed 40 shrinking regions. The four cases labeled
  `hamiltonian` separately had no selected regions.

### Per-input counts

UP, BVE and Stock count selected regions. Shrink counts strict savings in
both clauses and literal occurrences. Vars counts their interior variables.

| Family | Input | UP | BVE | BVE shrink | BVE vars | Stock | Stock shrink | Stock vars |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| fpga-routing | b400f236 | 3 | 3 | 3 | 18 | 0 | 0 | 0 |
| planning | 7df8389c | 7 | 7 | 7 | 64 | 1 | 1 | 5 |
| influence-maximization | 98c53d2e | 409 | 362 | 98 | 1,176 | 84 | 53 | 373 |
| cellular-automata | cd361d33 | 0 | 0 | 0 | 0 | 17 | 13 | 66 |
| hardware-verification | 727cd7c5 | 123 | 0 | 0 | 0 | 0 | 0 | 0 |
| graph-isomorphism | 0a11a3dc | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| baseball-lineup | 792b33e1 | 5,525 | 1,727 | 666 | 6,609 | 77 | 76 | 665 |
| hamiltonian | c3e53c35 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| hardware-model-checking | 2c7cb0ff | 698 | 634 | 256 | 1,579 | 0 | 0 | 0 |
| software-verification | 6008b958 | 27,523 | 25,640 | 15,122 | 102,440 | 155 | 155 | 775 |
| maxsat-optimum | 48e9f29a | 128 | 128 | 128 | 1,660 | 0 | 0 | 0 |
| hypertree-decomposition | 04157f71 | 328 | 328 | 0 | 0 | 0 | 0 | 0 |
| software-verification | e8209cd0 | 28,976 | 27,340 | 23,048 | 167,577 | 37 | 37 | 221 |
| tseitin-formulas | ff5170c6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| hamiltonian | d195412a | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| scheduling | 62278753 | 50 | 30 | 30 | 165 | 0 | 0 | 0 |
| independent-set-reconfiguration | a4bffff2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| hamiltonian | af05a6b6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| relativized-pigeon-hole | 189e5991 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| hamiltonian | b44ea915 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| software-verification | eb659cd2 | 21,442 | 19,960 | 11,772 | 79,770 | 0 | 0 | 0 |
| social-golfer | 70ce0cff | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| hamiltonian-cycle | 7f3b4902 | 0 | 0 | 0 | 0 | 40 | 40 | 363 |
| planning | 2aab943d | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| edit-distance | 3334919f | 367 | 367 | 0 | 0 | 0 | 0 | 0 |

## How the census works

1. [Normalize and propagate](pockets.hpp) duplicate literals, tautologies
   and root units. The small baseline repeatedly resolves variables with
   at most three distinct live primal neighbors when the number of unique
   non-tautological resolvents is at most the number of removed clauses.
   It propagates new units and requeues affected variables. The stock
   control uses the pinned CaDiCaL 3.1.0 executable with
   `-q -n -P1 -c 0 -o simplified.cnf`. It includes other preprocessing
   techniques as well as BVE. This does not isolate a particular pass.
   The 25 residuals also gave the same selected counts after a further
   degree-three pass.
2. Peel the minimum current primal degree up to 14, breaking ties by
   DIMACS ID. Complete the later neighbors to a clique. A vertex seen
   with over 48 neighbors is pinned for the rest of the scan, including
   vertices in clauses of width above 49. Other nodes retain edges to it.
   This bounds adjacency storage. Pinned vertices can still be boundaries.
3. Attach each peeled vertex to its earliest later peeled neighbor. Any
   filled edge stands for a path through earlier vertices. Consequently
   the variables below a vertex form a connected region and its root's
   later neighbors give its external boundary. Consider complete subtrees
   with 5 through 200 variables and boundary size at most 10. Traverse
   parents before children and take the largest qualifying subtrees by
   inclusion, suppressing descendants. Incomparable subtrees have no
   primal edge between their interiors. Boundaries may overlap.
4. [Project](projection.hpp) all clauses touching each selected interior.
   Assign each clause to its earliest peeled variable. As in RR175,
   combine the two Boolean extensions of each separator valuation by OR
   after intersecting all factors. The root table is the exact relation
   on the boundary. All selected regions completed within the 500-million
   cell stopping threshold per input and stage. The largest region after
   degree-three BVE had 26 variables. A zero count says only that this
   restricted forest search found none.
5. Export a candidate cover on paper only. Include every forced bit,
   then every binary implicate with neither literal individually forced.
   For uncovered forbidden assignments, drop bits in order as long as
   every matching valuation remains impossible. Negating the resulting
   partial assignment gives a clause. The cover is exact and its clauses
   are prime on that relation. The set need not be minimum or irredundant.
   Count savings only when both the row and literal totals strictly fall.

The [comparator](compare.hpp) also retries every interior variable with
**no degree cap**, permitting resolution only if the local set of clauses
does not grow. Of 51,130 shrinking candidates after degree-three BVE,
7,996 left some variable behind under this stronger local comparator.
On stock residuals the analogous number was 345 of 375. This test uses
a fixed order with retries. It does not rule out a better resolution
order, temporary growth, gate reasoning or further inprocessing.

The [Lean proof](../../formal/NPFormal/PocketProjection.lean) covers
simultaneous replacement and existence of local witnesses for each
shared external assignment, assuming exact covers. It also proves a
sufficient condition for widening forbidden partial assignments and
discharging a restriction. These are SAT semantics. Counts of interior
extensions are lost. The native forest implementation, proof emitter
and controller remain outside that formalization.

## Which short consequences genuinely need more than UP?

For each short clause, negate it and saturate the local premises by UP.
Deduplicate across pockets within one formula and exclude already explicit
binaries. After degree-three BVE, only 21 of the 746 units and 104,862
of the 260,700 new binaries lacked a local UP proof. Of these binaries,
103,047 came from e8209cd0 alone. Local failure is insufficient evidence
of a globally useful clause, since outside premises may also propagate.

[Full-formula propagation](units.cpp) on the baseball input confirmed all
21 post-BVE units resisted individual failed-literal probing. Before BVE,
14 of 75 units resisted it. Ten of those literals also occur in the
post-BVE set. The certificate below covers the 14 pre-BVE units directly
on the original formula. It does not back-translate the other post-BVE
units.

For the stock residuals only **one of three units and 137 of 2,036 new
binaries** lacked a local UP proof. Testing the whole residual separately
under each negation left **one unit and 126 binaries**. These are individual
tests, with no accumulated new clauses. The results are consequences
of the specific simplified CNFs. Their literal identities need not
survive model reconstruction to the input.

| CNF used as premises | Units | Binaries | Premises cited | RUP additions | Prefix bytes | External check s |
|---|---:|---:|---:|---:|---:|---:|
| Original baseball 792b33e1 | 14 | 0 | 114 | 7,545 | 601,334 | 2.392 |
| Cellular automata cd361d33 residual | 1 | 64 | 451 | 36,293 | 3,361,433 | 0.306 |
| Hamiltonian cycle 7f3b4902 residual | 0 | 62 | 1,224 | 8,239 | 580,858 | 0.112 |

[The compiler](units.py) restricts each pocket by falsifying the
candidate clause C. Unit reasons justify root simplifications on original
IDs. The Python bucket solver refutes the restricted inputs, ordering
interiors first. Add C to each derived clause. Negating the lifted clause
reinstates the restriction, so the same ordered RUP hints suffice.
Slice the proof backwards from its conclusions and renumber. No fresh
variable, RAT rule or unproved activation assumption appears in the
saved prefixes.

We used two checks. A strict RUP interpreter checked every addition.
To run `lrat-check` on an incomplete prefix, a separate query asserts
that some claimed conclusion fails. On the baseball input this is
one extra disjunction of negated units. Otherwise a fresh selector for
each conclusion implies the negation of each of its literals, and one
selector must hold. The checker receives the full CNF, query and
renumbered prefix. Only the closing steps cite the query. These are
refutations of **counterexample queries**, not refutations of the
three benchmarks. [Measurements and hashes](units.json) distinguish
these proof files from the original-ID [prefixes](certificates).

The [offline replay](replay.py) checks exactly the cited rows. It checks
their saved digests but cannot authenticate their position in an absent
original CNF. Regenerate the full query checks below for that guarantee.
All three stock residuals used for global UP checks were regenerated and
hash-matched before certification.

## Controller experiment

The [native screen](../../native_sat/completion.hpp) reads at most 2,048
complete clauses with a 65,536-token ceiling on eligible regular files.
A short sample can grant time but cannot justify an answer. The
[controller](../../native_sat/route.py) still starts with 100 ms. At
that deadline it reads one line and may extend **total** frontend time
from the start of the attempt, always clipped to the overall solver limit.
It never extends a backend. The existing transport window stays at 3 s.

| Signal | Trigger | Default total | Disable |
|---|---|---:|---|
| Binary choice | Uniform even width 4 through 12, compatible row count, repeated incidence bundles of half that width | 600 ms | `--binary-ms 0` |
| Dense support | At least 64 clauses per variable, at least 75% binary in the sample and wider rows covering at least half the variables | 6 s | `--support-ms 0` |

The [66-run ablation](windows.json) uses the **same binary** in both
arms. Only the two new deadlines change. Each input ran in both
configurations with alternating order. Each earlier 3.0 target received
two extra paired repetitions. No CDCL fallback ran.

* FPGA routing and GI timed out in all three 100 ms controls each.
  With the windows enabled, all six refutations checked. Median solves
  were 154 ms and 3.85 s respectively. No extension was used on the
  other 23 inputs.
* Tseitin and relativized pigeonhole solved three times per configuration
  within 100 ms. The two arms therefore closed two versus four distinct
  inputs. The earlier improvement at eight seconds now fits the adaptive
  controller on this retired sample.
* This measures the deadlines. It does not measure overhead relative
  to a build without prefix sampling. Unseen encodings may cause false
  activations, and a shuffled file with few long clauses early can still
  miss the dense support window.

## Validation and reproduction

[Oracle cases](oracle.py) independently enumerate small truth tables
and check live-variable projections after preprocessing. They verify
connectivity, actual external scopes, noninterference, projected tables,
equivalence and primeness of the exported cover. The [138-case
run](oracle.json) includes 152 preprocessing comparisons, 141 region
checks, two local contradictions and 30 preprocessing conflicts.

Linux measurements used GCC 11.5, Python 3.12 and up to three concurrent
workers. The direct scan used a per-process address-space limit of
8,200,000 KiB. A first attempt to preprocess 6008b958 exhausted that
limit. All 25 stock runs completed with a 20 GiB per-process limit and
210 s preprocessing timeout. These are offline research budgets.
Discovery time is excluded from all claimed savings. No competition
ranking or net solve estimate is inferred.

From the repository root, offline checks require only the repository
and Python. The compressed prefix files have no dependency on a server.

```sh
python -B -m np.benchmarks.atlas31.replay
python -B -m unittest np.benchmarks.atlas31.test_evidence
(cd np/formal && lake build NPFormal.PocketProjection)
```

For full regeneration use a disposable Linux workspace with ample disk
and memory. Retain the checked-in records separately. The cases module
fetches only the 25 selected GBD inputs and checks both digests. The
stock binary used for the residual experiment is pinned by its digest
in after.json. Match that build to regenerate the same residuals and
the second set of certificates. Compiler paths below assume GCC 11.5
and the default project pins.

```sh
export CC=/usr/bin/gcc CXX=/usr/bin/g++ SOURCE_DATE_EPOCH=1797552000
python3 -B -m np.native_sat.build --fetch --dependencies-only
python3 -B -m np.native_sat.build --frontend-only
python3 -B -m np.benchmarks.atlas31.cases
g++ -std=c++17 -Wall -Wextra -Wpedantic -O3 np/benchmarks/atlas31/pockets.cpp -o pocket-scan
g++ -std=c++17 -Wall -Wextra -Wpedantic -O3 np/benchmarks/atlas31/units.cpp -o pocket-units
python3 -B -m np.benchmarks.atlas31.oracle
python3 -B -m np.benchmarks.atlas31.census
python3 -B -m np.benchmarks.atlas31.after
python3 -B -m np.benchmarks.atlas31.units new-certificates
python3 -B -m np.benchmarks.atlas31.windows
```

The unit compiler reads the archived stock record for the residual digest
checks. The census command produces the extended comparator record
`compared.json`. All measurement commands print JSON apart from the fetch
step. Binary names and timed commands are local to the scratch workspace.

**Next experiment.** On the two residuals with proven additional
consequences, compare an unchanged backend, a replay-only control and
a short-consequence arm using identical preprocessing. Keep proof
continuity and original model reconstruction as acceptance criteria.
A wholesale rewrite of every detected region has little support in
these data.
