# Atlas 3.1 held-out evaluation

**Atlas 3.1 gained four verified solves over 3.0 with each backend
on 29 targeted instances.** Each backend gained the same two relativized pigeonhole and two
mutilated chessboard cases. On the primary, unstratified draw,
3.1 tied 3.0 at **9/32** with CaDiCaL and was 4.04 s slower in
summed PAR-2. Neither frontend decided any of the 32 broad inputs.
There were no paired solve losses to 3.0 or stock on either sample.

| Sample | Backend | Stock | 3.0 | 3.1 | 3.1 vs 3.0 | 3.1 vs stock |
|---|---|---:|---:|---:|---:|---:|
| Broad, 32 | CaDiCaL | 8 | 9 | 9 | +0 / -0 | +1 / -0 |
| Broad, 32 | Kissat | 10 | 10 | 11 | +1 / -0 | +1 / -0 |
| Broad, 32 | AE-Kissat-MAB | 12 | 12 | 12 | +0 / -0 | +0 / -0 |
| Focus, 29 | CaDiCaL | 5 | 13 | **17** | +4 / -0 | +12 / -0 |
| Focus, 29 | Kissat | 5 | 12 | **16** | +4 / -0 | +11 / -0 |
| Focus, 29 | AE-Kissat-MAB | 5 | 12 | **16** | +4 / -0 | +11 / -0 |

The [full tables](RESULTS.md) show per-instance times, paths,
deadline grants, memory, overhead and comparisons. Of 549 scored
runs, 73 returned checked models, 121 returned checked refutations,
343 timed out and 12 hit the memory limit. There were zero failed
checks and zero checker timeouts. All 12 memory kills involved the
three CaDiCaL arms on four broad inputs. The 61 unscored frontend
controls gave 14 checked refutations, 26 UNKNOWNs and 21 timeouts.
Neither release received a binary, support or planning extension.
This draw supplies no evidence about the revised GI grant heuristic.

## Five new frontend refutations

Both releases solved the same three Tseitin and four perfect matching
formulas before CDCL. The new frontend solved all four boards and
three of five relativized pigeonholes. That brings it to 14 structural
refutations, up from nine. All 14 repeated across all three backends
and in the separate control. Median times below use the three timed
frontend stages per input. The table counts only the five new ones.

| GBD | Family | Proof path | Median ms | Additions | 3.0 outcome |
|---|---|---|---:|---:|---|
| 65ff9156 | Relativized PHP | RR179 | 9.53 | 3,017 | All timed out |
| d518d21a | Relativized PHP | RR179 | 5.38 | 2,958 | All timed out |
| d7f381cd | Chessboard | RR181 | 36.21 | 26,138 | All timed out |
| fe8b1ef7 | Chessboard | RR181 | 54.70 | 42,221 | All timed out |
| 8d458780 | Chessboard | RR181 | 35.89 | 26,138 | All three backends solved |

* **RR179.** The two new address proofs use (demands, sites, colours)
  = (4,80,3) and (6,28,5). On the shared 14 by 14 case `9f7ec7ef`
  the proof shrank from 117,028 to 14,800 additions and from
  5,056,430 to 779,950 bytes. The two remaining misses have distinct
  limits. The (60,60,59) formula `23c4e178` exceeds the 48-demand
  cap. On (8,250,7) `eaf2f080`, all three 3.1 screens hit the 100 ms
  deadline. A separate direct run verified a 34,083-addition proof
  occupying 21,185,877 bytes. Three [unscored repetitions](cutoff1.json)
  with a 600 ms allowance produced this exact digest in 113.80,
  110.45 and 109.83 ms. A conditional deadline for verified
  palettes is worth testing in a future release. The frozen
  budgets remain unchanged.
* **RR181.** All three new boards used mixed-width recovery.
  On `8d458780` the 3.0 CaDiCaL arm took 56.44 s and produced
  177,959,097 bytes of binary proof. The new frontend took about
  36 ms and produced 1,349,442 bytes of text LRAT. This is a
  speedup on an already solved case, so it contributes zero to
  the paired solve gain.
* **RR180.** No held-out solve used the omission proof. A separate
  [encoding census](profile.json) shows that none of the 29 focus
  inputs passed even its initial screens. Eleven exceeded size
  limits, eight had no ternaries and ten failed the signed-demand
  screen. All five independent-set and all four MaxSAT cases
  exceeded 50,000 clauses. On the four cardinality inputs the
  binary filter proposed 786, 0, 1,424 and 1,419 distinct signed
  literals, outside the accepted range. Family labels do not imply
  the presence of a usable counter. These findings do not establish
  that an alternative extraction would succeed.

The native checker validated each timed structural proof. After both
[measurement digests](receipts.json) were sealed, [independent
replay](../atlas33/strict.py) checked all 15 distinct proofs for
the 14 timed cases. This covers 359,221 additions, comprising
100,272 RUP, 184,470 non-vacuous RAT and 74,479 pure-pivot additions,
and 72,667 deletions. The [focus records](replay1.json) tie
each timed digest to its direct regeneration. [Broad replay](replay0.json)
has no structural hits. The census also gave each of the 15 focused
3.1 misses a separate 15 s direct attempt. Only `eaf2f080` closed.

## Broad attribution and follow-up

Two differences in the broad scores came through ordinary CDCL
after the frontend reached its cap. On influence maximization
`df4c86b3`, Kissat finished with 3.1 at 57.30 s while stock and
3.0 timed out. On subgraph isomorphism `e47586f8`, both Atlas
versions finished with CaDiCaL (57.58 and 59.53 s) while stock
timed out. The [90 s control](cutoff0.json) reran these six
configurations concurrently on separate free cores after scoring.

| Input | Stock | 3.0 | 3.1 | Check |
|---|---:|---:|---:|---|
| df4c86b3 | 51.26 s | 51.27 s | 51.42 s | Three models verified |
| e47586f8 | 50.04 s | 49.91 s | 50.03 s | Three byte-identical verified LRAT proofs |

This run used fewer concurrent workers than the main run. All six
finished inside 60 s. The observed margins are sensitive to timing
and provide no evidence that 3.1 improved CDCL search on the broad
draw. The two [controls](cutoff.py) leave every scored result intact.

The [retired counter control](profile.py) separately verified
`0fa86232`, its relaxation after deleting all 102 padding units,
and the same relaxation with all variables complemented. Each
uses 151,007 checked additions. The original proof is byte-identical
to [study 34](../atlas34/README.md). These controls establish
non-reliance on the padding units for this example and exercise
both signs. They are excluded from both scores.

## What changed in the counter detector

[RR180](../atlas34/README.md) refutes an at-most-L sequential
counter on n signed literals if n-L omissions must fit in only
n-L-1 disjoint cliques of binary demands. For an independent set of
size at least K, use x(i) = NOT y(i). Then x(i) OR x(j) is the edge
exclusion, and at most n-K of the x literals may hold. The original
reader already tracked signs. It inferred L from the number of
padding units and tried only four starts with one outgoing arc.

The [new reader](../../native_sat/threshold.cpp) proposes L as one
plus the maximum number of ternary increments containing the negation
of a signed input. An interior step with all thresholds present has
one binary implication and L-1 such increments. This works for
rectangular counters without padding units and for triangular counters
that omit unreachable early flags. Many early triangular inputs have
only one binary arc. The first also lacks any increment predecessor.
We still verify the complete path, all carries, increments and
overflow exclusions and the actual clique cover before proving
anything. The proposal and symmetry of the signs are discovery aids.

The bounds remain 160 inputs and 2 to 30 cliques. The signed
degree filter, unrelated ternaries, missing steps or a different
counter layout can still prevent detection. [Native tests](../../tests/test_native_hall_transport.py)
exercise the two polarities, signed permutations, unrelated units,
missing clauses and adjacent satisfiable bounds. The abstract
[Lean proof](../../formal/NPFormal/HallTransport.lean) is unchanged.
It uses only forward implications. The extractor itself is tested
through certificate replay.

## Selection and freeze

The [solver revision](https://github.com/GregoryMorse/NP-complete/commit/ac85fc1d7d36254391cc30fd29a7906964d5a8fe)
was published before drawing inputs. The
[study plan](https://github.com/GregoryMorse/NP-complete/commit/506d8c38ad09072272cd6ff11c0946483ec6ee0d)
and identical [binary freezes](freeze.json) on both hosts preceded
any CNF download. The study compares against the [frozen 3.0
control](../atlas33/freeze.json), including its own controller.
Both machines built the published sources with GCC 11.5.0 and
Python 3.12. All seven shared executable digests matched study 33.

[Selection](select_cases.py) used seven hash-pinned Main track metadata
tables. It excluded Main 2025 and 2026 identifiers and isomorphism
hashes, plus 19 earlier input locks, then retained the first
known-answer representative per remaining isomorphism hash in Main
2020 through 2024. The eligible set uses study 33's family list plus
vertex cover. During metadata review we added a filename exclusion
for cryptography-related workloads before publishing the plan. This
reduced the pool from 819 to 807 and replaced two software verification
entries in the provisional broad draw. The rank salt, family caps and
order stayed fixed. No runtime or formula data entered selection.

* **Broad.** First 32 by the digest of `atlas31-heldout-v1/` followed
  by the GBD ID, without status or family quotas. These span 17
  families with 13 SAT and 19 UNSAT labels.
* **Focus.** Take the next ranked entries in each requested family
  up to its cap, with no backfill. All five remaining relativized
  pigeonhole, all four cardinality and all four perfect matching
  entries appear, plus five independent-set, four MaxSAT optimum,
  four mutilated chessboard and three Tseitin inputs. No eligible
  vertex-cover entry remained. Total 29, with 4 SAT and 25 UNSAT.

The [broad](inputs0.json) and [focus](inputs1.json) locks have
61 distinct expanded and compressed file digests. None of the
expanded hashes matches the [576 retired formulas](retired.json).
The selected GBD IDs and isomorphism hashes were also absent from
the tracked `np` tree at the solver release. These are fresh
instances from familiar families. This draw cannot establish a
competition ranking.

## Protocol

One shard per idle server, 32 and 29 physical cores respectively.
Each input stays on one core throughout its ten trials. Arm order
is a deterministic permutation per input. Each trial has a 4 GB
cgroup limit including the checker, no swap, 60 s solver budget
and a separate 180 s checking allowance. Aggregate memory limits
remain below half the RAM of each server. Both use solver seed 0.

Each sample compares stock CaDiCaL 3.1.0, Kissat 4.0.4 and
AE-Kissat-MAB to 3.0 and 3.1 ahead of each of the same three
backends. The primary metric is verified solves on the broad draw
with CaDiCaL and then summed PAR-2. Unverified answers and misses
cost 120 s. Checking time is separate. All SAT models must satisfy
the original DIMACS. UNSAT requires checked text frontend LRAT,
decoded CaDiCaL binary LRAT or checked binary DRAT from the
Kissat variants. Binary proof writes use 64 MiB cache advice.

The default 100 ms frontend can grant 600 ms for binary choice,
3 s for planning or 6 s for dense support. These are total
deadlines. Each input also has one unscored frontend-only 3.1
control with the binary and support extensions disabled. Bucket
elimination, symmetry rewriting, live inprocessing and pocket
injection were off. No GI-specific changes were made after study 34.

## Reproduction

Run the offline audit from the repository root.

```sh
python -B -m unittest np.benchmarks.atlas35.test_panel
python -B -m np.benchmarks.atlas35.report
```

[The selection manifest](selection.json) lists source URLs and
metadata digests. To regenerate it use the seven exact snapshots
in ascending year order as arguments to
`python -B -m np.benchmarks.atlas35.select_cases` in a disposable
checkout with no pre-existing selection or retired file in study 35.

Use separate fresh Linux directories for timing. Follow the
[study 33 compiler and source setup](../atlas33/README.md#reproduction),
using `ac85fc1` for the release, `2025299` under `old/` and the
study 35 scripts and input selection at their tracked paths. Restore
the four source archives using the pinned [native](../../native_sat/build.py)
and [reference](../blind25/build.py) tools. The public controller
also uses study 33's [strict checker](../atlas33/strict.py).
Set `shard=0` or `shard=1` on the respective machines after checking
available RAM, cores 32 through 63 and disk. Compare hashes against
the archive at each step. The runner creates fresh output files in
the scratch root.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
nice -n 15 bash np/benchmarks/atlas26/build.sh
python3 -B -m np.benchmarks.atlas35.run freeze
sha256sum freeze.json
nice -n 15 python3 -B -m np.benchmarks.atlas35.run fetch "$shard"
sha256sum inputs.json
nice -n 15 python3 -B -m np.benchmarks.atlas35.run run "$shard"
sha256sum measurements.json
# After sealing both score archives, run the unscored checks.
(ulimit -v 4500000 && nice -n 15 python3 -B -m np.benchmarks.atlas35.replay > replay.json)
if [ "$shard" = 1 ]; then
  (ulimit -v 4500000 && nice -n 15 python3 -B -m np.benchmarks.atlas35.profile > profile.json)
  (ulimit -v 3900000 && taskset -c 54 nice -n 15 python3 -B -m np.benchmarks.atlas35.cutoff > cutoff.json)
else
  nice -n 15 python3 -B -m np.benchmarks.atlas35.cutoff > cutoff.json
fi
```

Exact timings and outcomes near deadlines can vary on repetition.
