# Atlas 3.6 development study

**Start certified wire sweeping on the two sorting circuits.** On those
two inputs alone, original clauses established 79 of 132 candidate
equivalences by unit propagation. Both multiplier miters had much
stronger evidence for arithmetic reasoning. Their recovered cones
contained 287 and 283 full-adder pairs.

The [measurements](RESULTS.md) reuse the [seven-year sample](../atlas43/README.md).
The only new default solver path here is [restored Hall](#rr199-restored-hall).
The circuit census and search settings are experiments. The earlier
competition scores stand as measured.

## RR198. Which wire matches can we prove?

[Selection](inputs.py) includes all eleven verification and equivalence
inputs on which all three configurations timed out, plus all four solved
controls in that group. Seven other misses had a different failure mix.
One input in the eleven still has unknown status. The [tables](RESULTS.md)
retain the exact family labels and GBD prefixes.

| Retired input | Observation | Next test |
|---|---|---|
| Pancake vs selection sort, `d4256f75` and `8e1f70e5` | Zero structural duplicates. Original clauses proved 38/55 and 41/77 sampled links, including 72/93 balanced links in total. | Emit both implications before substituting a wire. Compare with backend simplification alone. |
| Equivalence, `f626408e` | 56,038 structural duplicates and 39,719 further balanced candidates. Of 128 probes, local checks proved 34 and raw propagation proved 20. Only 12 passed both. | Measure the extra links obtained by a bounded local solver after propagation. |
| Multiplier miters, `c7449e5b` and `0811f761` | Just 6 and 26 balanced candidates. A carry matched 287/552 and 283/537 distinct three-input sum outputs. Neither cut search hit a cap. | Test column and carry relationships in the recovered arithmetic. |
| RISC, `2e808d21` | 197,420 balanced candidates. None of the 128 sampled links passed either two-way check. There are also 5,930 full-adder pairs. | Require checked yield before committing to a large sweep. |
| Software verification, `b3cf73d0` and `16a0949c` | 0/256 local identities. Both have ambiguous gate orientations, feedback cuts and truncated cut searches. | Inspect the residual constraints before interpreting the high match counts. |
| Two depth-one miters, `b7f30726` and solved control `770180d4` | 72,679 and 33,650 structural duplicates. Neither added any nonconstant candidates after structural grouping. | Use these as controls for structural congruence. |

### How to interpret the census

The [offline reader](census.cpp) removes repeated literals and tautologies,
propagates units, then requires complete clause patterns for signed ANDs
of fan-in 2 through 16, guarded MUX equalities, majority triples and
two- or three-input XORs. The majority scan skips outputs with over 64
candidate edges. For ambiguous drivers it keeps the first gate.
Complete XOR tables use the highest unassigned variable as output.
The JSON records ambiguity, XOR ties and cuts. When topological ordering
stalls, one blocked wire is made free. The DAG relaxes the input.
Its free wires may include auxiliary variables and its depth depends on
orientation. For example, a depth of one describes the recovered portion.

* **Simulation.** Two streams of 256 patterns each use `mt19937_64`
  seeds 4400256 and 4400512 on free wires. Sort gate outputs by equal
  signatures up to complement, first for 256 patterns, then for all
  512. Separate sampled constants. A constant at 256 can enter a
  nonconstant class at 512. Recursive signed structural hashing gives a
  baseline independent of simulation. For a class spanning g structural
  groups, count g minus one links from one group to the others. A balanced
  signature has at least one eighth of each value. No simulated assignment
  satisfied the full formula, even on the known SAT control.
* **Adder density.** Compose truth tables on cuts of up to three
  variables, allowing signed inputs and inverted outputs. Count pairs
  of distinct sum and carry outputs per shared support. The tests are
  XOR2 with a signed conjunction, and XOR3 with signed majority.
  A gate can participate in several matches. The fraction of distinct
  sum outputs paired with at least one carry avoids that multiplicity.
  Cuts can overlap, so a count of pairs does not establish a physical
  adder layout. Expansion uses only gates with two or three inputs,
  up to 16 cut functions per wire and 256 child-extension attempts.
  On `0811f761`, for example, no explicit XOR driver survived extraction,
  yet the cuts recover 620 two-input sum outputs.
* **Cost.** The largest measured child RSS was 1,296,116 KiB.
  Census time includes reading the formula, simulation, cut enumeration
  and generating probes. It reached 25.53 s on `16a0949c`. This cost
  rules out running the full diagnostic on every frontend miss.

### Two checks with different meanings

[study.json](study.json) includes full repeated-class histograms and
the sampled signed links. At 512 patterns, reservoir sampling with seed
44512 kept up to 64 balanced and 64 skew candidates separately per
input. These strata have different sample fractions. Aggregate counts
describe the probes, not a population-wide success probability.

1. [Local miters](census.py) assert disagreement on the sign-aligned
   pair. Expand six levels of recovered gates, up to 2,048 expanded
   nodes, leaving frontier inputs independent. CaDiCaL 3.1.0 at 200
   conflicts returned 165 identities checked with `lrat-check` and 870
   local differences checked by model replay. All 1,035 probes returned
   an answer. These certificates cover the re-encoded cones only.
   Extraction is outside the proof. A local difference may violate
   constraints omitted from the cone.
2. [Original-clause replay](original.py) independently tries each
   implication by reverse unit propagation (RUP) against the original
   DIMACS IDs. This follow-up covers every probed input with at most
   three million clauses, ten formulas and 779 pairs. Each successful
   direction is backward-sliced and checked by the separate
   [strict unit checker](../atlas33/strict.py). No gate assumptions or
   earlier learned implications enter these checks. [original.json](original.json)
   records both hint lengths per probe in order, zero for failure, and
   the digest of each reconstructed LRAT prefix.

| Local result | Both directions by original RUP | One | Neither |
|---|---:|---:|---:|
| Identity | 114 | 26 | 25 |
| Difference | 49 | 247 | 318 |

**163** pairs passed both original implications, including 49 local
differences. Conversely, an identity may require more than unit
propagation. On UNSAT formulas these are short redundant clauses,
not evidence of unrestricted functional equality. No candidate was
injected into a competition solve. The experiment establishes the
availability of short proofs. A separate solve comparison is needed
to establish a speedup.

## RR199. Restored Hall

The lone missed pigeonhole input `3aef3d8d` (`php12e12`) has 156
declared variables and 937 clauses. It contains twelve 12-cliques
of signed choices with 792 binary exclusions, one intact demand
and 144 clauses of the form `tail OR -competitor`. This is the exact
pattern left by resolving away 12 disjoint cells in a 13 by 12
rectangle. No particular preprocessing history is assumed.

[restored.cpp](../../native_sat/restored.cpp) checks the clause count,
cliques, consistent literal signs, disjoint rows, one missing cell
per affected row and column, and every required resolvent. For a missing
cell, introduce a fresh x with the row `x OR tail` by vacuous RAT.
Each added exclusion `-x OR -competitor` has just that row as its opposite
pivot. Its resolvent is an original clause. One shared RR145 Hall proof
then closes the rectangle. With e missing cells and k slots the cost is

```text
e (k + 1) + (11 k^3 - 6 k^2 - 2 k) / 3 additions.
```

[RestoredHall.lean](../../formal/NPFormal/RestoredHall.lean) proves
the local elimination equivalence, the reconstructed contradiction
and the arithmetic count. The recognizer and emitted LRAT are tested
separately. The path requires the exact whole-formula shape, 3 to
64 slots, at least one missing cell, and at most one million declared
variables. Disabling tables or Hall bypasses it.

[Three runs](hall.json) under the ordinary discovery budget returned
the same 221,531-byte proof, **4.55 ms** median solve and **11.10 ms**
median LRAT replay. Strict replay counted 1,662 RUP, 2,806 non-vacuous
RAT and 1,728 pure additions, 6,196 total. The [tests](../../tests/test_native_restored.py)
also exercise signed shuffles, partial elimination, SAT controls
with missing premises, and DRAT output.

## RR200. SAT search settings

The [first comparison](phases.py) takes the 15 SAT cases with differing
solve coverage in study 43. It runs seven settings on seeds 0, 1 and 2,
315 trials. With one option changed at a time, `--target=2` led at
27/45 vs 23/45 default, nine wins and five losses. Disabling walking
or setting rephase to zero each solved only 8/45. The [follow-up](control.py)
then compared the leader and default on the remaining 35 archive SAT
inputs, seeds 0 and 1. Target 2 verified 21/70 vs 17/70 with four wins
and zero losses. The gains were on scheduling, influence maximization,
social golfer and RBSAT, each at one seed.

Pooling only seeds 0 and 1 gives **39/100 vs 33/100**, eleven wins
and five losses, 8,093.41 vs 8,583.76 s PAR-2. At least one seed
solved 22 vs 20 distinct inputs. The first sample was selected for
disagreement, the follow-up after seeing the first result. Neither
tests UNSAT impact, and all cases were previously measured. Keep
the default pending a fresh mixed-status comparison.

All 455 trials use the study 43 CaDiCaL binary alone, 60 s wall
time, a 4 GB decimal cgroup per trial, no swap, binary proof mode
with cache advice, and separate original-CNF model checking.
Each input-seed block stays on one physical core with options ordered
by a deterministic hash. Each shard ran at low priority on a separate
Linux host. Across settings the 171 SAT results all passed checking,
243 trials timed out and 41 ran out of memory.

## Reproduction

From the repository root, offline checks and regeneration use

```sh
python -B -m np.benchmarks.atlas44.report
python -B -m unittest np.benchmarks.atlas44.test_evidence np.benchmarks.atlas44.test_census
python -B -m unittest np.tests.test_native_restored
(cd np/formal && lake build NPFormal.RestoredHall)
```

The small circuit controls require a C++17 g++ compiler. Build
`python -B -m np.native_sat.build --frontend-only` for native checks,
with the repository's checkers installed. [Receipts](receipts.json)
pin transferred measurements. The inputs and solver/checker hashes
come from [study 43](../atlas43/freeze.json). Temporary CNFs and
proof files are regenerated by the scripts.

For server replay use a clean Linux checkout with that toolchain.
Run `python3 -B -m np.benchmarks.atlas44.inputs --census` to populate
the verified public input cache, then

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic np/benchmarks/atlas44/census.cpp -o census
python3 -B -m np.benchmarks.atlas44.census
python3 -B -m np.benchmarks.atlas44.original
python3 -B -m np.benchmarks.atlas44.hall
```

For each shard s in 0 and 1, run `python3 -B -m np.benchmarks.atlas44.phases s`
from a separate empty working directory with the checkout on PYTHONPATH.
Use another empty directory for `python3 -B -m np.benchmarks.atlas44.control fetch s`
then `python3 -B -m np.benchmarks.atlas44.control run s`. Substitute
the shard number for s. These runners expect delegated systemd cgroups,
idle physical CPUs beginning at 32 and enough RAM for the declared
concurrency. Preserve each output with the shard suffix shown here.
Times, memory and near-cutoff outcomes will vary between machines.
