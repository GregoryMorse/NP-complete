# Conditional support learning on signed DIMACS

**Follow-up.** [RR132](CRAFTED_GI.md) closes the second GI case by
conditional support and parity projection. The measurements below
describe the earlier RR131 baseline.

A [standalone C++17 prototype](support.cpp) regenerates [RR130](CFI_SUPPORT.md)
byte for byte with **24 MiB generator peak RSS**. The specialized generator
used 135.4 MiB. On the other graph-isomorphism input the new code
produces a checked **partial** proof with 6,648 units. Atlas 0.3 and the
original blind scores are unchanged.

## What ran

The [census](support_census.json) contains 12 retired Main 2025 pilot cases
and all 40 retired blind25 cases. The [driver](support_census.py) checks
the expanded input hashes. Linux, GCC 11.5.0, Python 3.12.7, cached files,
one process tree at a time, low priority, 1,800,000,000 bytes per scope,
swap disabled. Each generator has 30 seconds. Full proofs have a separate
300-second replay limit. These are development measurements on known inputs.

* **One complete proof.** On `0ed8c064`, 15,027,200 binary exclusions and
  128 rows yield 4,096 classes of two literals. The generator made 82,706
  recursive calls and retrieved 659,536 distinct original binary IDs. The
  95,258,903-byte trace has exactly the SHA-256 of the
  [archived proof](cfi_original.lrat.xz) after decompression. Independent
  `lrat-check` accepted all 86,981 additions against the original CNF.
  Generation took 2.509 seconds and replay 4.006 seconds. The older generator
  took a median 1.978 seconds. The new run trades time for memory. Generator
  cgroup peak including file cache was 133,087,232 bytes.
* **30 checked prefixes in 21 families.** Eight pilot cases and 22 blind25
  cases yielded 186,227 additions across incomplete proofs. They include
  7,689 unit, 178,280 binary and 258 ternary lines. Summing distinct
  clauses within each prefix gives 186,197. Intermediate steps count.
  Every line passed the [independent Python unit-propagation checker](support_cdcl.py).
  The sparse graph case `6ff70a3a` used 42,048 classes and produced 21,417
  steps, including 14,511 binary lines. Its 12 strengthening rounds hit
  the work limit. The prefix establishes no final verdict.
* **19 searches yielded no additions.** Two further inputs were scan-only
  controls. Extraction caps omitted eligible rows or exclusions on 24 inputs.
  49 searches reported a budget stop. A zero count says little about what
  a larger search or another row selection would find.

The table reports retained rows, distinct input exclusions, unit and binary
addition lines, and wall time through proof generation. A star marks a
truncated extraction. Two entries in a cell follow manifest order.

| Family | Rows | Exclusions | Units | Binaries | Seconds |
|---|---:|---:|---:|---:|---:|
| GI, shuffled CFI | 128 | 15,027,200 | 128 | 5,116 | 2.509 |
| GI, crafted | 440 | 11,133,388 | 6,648 | 14,511 | 2.351 |
| Rooks | 65,536* | 13,816 | 0 | 1 | 0.332 |
| Sudoku | 49,327* | 65,507 | 0 | 16,384 | 0.557 |
| Clique coloring | 15,633 | 3,211 | 0 | 0 | 0.183 |
| Scheduling | 195 | 439 | 0 | 0 | 0.234 |
| School timetabling | 60,252* | 87,228 | 0 | 0 | 0.290 |
| Edge matching | 19,176 / 65,536* | 1,980 / 8,242 | 0 / 0 | 0 / 0 | 0.187 / 0.218 |
| Mechanical master key | 533 / 656 | 1,248 / 1,422 | 0 / 0 | 0 / 0 | 0.198 / 0.189 |
| Hamiltonian | 400 / 280 | 3,296 / 2,307 | 0 / 0 | 27 / 21 | 0.220 / 0.234 |
| Hamiltonian cycle | 65,536* / 65,536* | 25,043 / 24,463 | 0 / 0 | 0 / 1 | 0.241 / 0.267 |
| Graceful production | 65,536* / 65,536* | 8,858 / 7,041 | 0 / 854 | 5,087 / 2,498 | 5.801 / 3.088 |
| Bitvector | 65,536* / 12,249 | 15,133 / 24,340 | 5 / 0 | 16,384 / 0 | 0.520 / 0.186 |
| Miter | 5,712 / 4,992 | 11,424 / 9,984 | 0 / 0 | 447 / 389 | 0.179 / 0.175 |
| Cryptography-Simon, scan only | 8,320 / 9,568 | 2,560 / 2,944 | — | — | 0.009 / 0.009 |

## Does the prefix help CDCL?

The [paired diagnostic](support_pairs.json) ran CaDiCaL 3.1.0 with and
without each checked prefix. It used the nine prefix-producing inputs from
the families listed in the [runner](support_pairs.py). Both variants had
five seconds for loading and solving. Prefix generation, validation,
rewriting, model checking and final proof replay are outside this time.
The seeded order varied within pairs. This measures a change in CDCL
behavior, and gives the augmented variant free preprocessing.

* Both solved two of nine at seed 0. Both returned a verified model on
  `695d8f6a` and a replayed UNSAT proof on p-center. On the latter, adding
  the search cost alone turns roughly 11 ms into about 210 ms.
* We added seeds 1–4 on both Hamiltonian inputs after seeing a seed-0
  timing difference. On `695d8f6a`, appending 21 clauses helped two seeds
  and slowed three. On `22df1827` the original solved seed 2 and the
  augmented version timed out. Across all 17 pairs there were **zero new
  solves and one lost solve** with the prefix.
* On the crafted GI case, the baseline hit the cgroup memory limit at
  the time boundary and the augmented run timed out. An earlier paired
  pass was interrupted on its last baseline. The archived full rerun
  used `OOMPolicy=continue` and recorded the cgroup OOM kill counter.
  None of these runs established a verdict on this instance.

Keep the learner opt-in. The strongest evidence is for complete, cheap
structural refutations. Counting partial lemmas alone is a poor criterion
for running the pass. The next controlled comparison should separate
cheap unit and pair sweeps from the budget-consuming deeper search.

## Inference and replay

1. Retain any bounded subset of clauses with 3–256 distinct variables as
   rows. Both signs are legal. A binary clause `(-a, -b)` forbids selecting
   signed choices `a,b` together. The input may contain arbitrary other
   clauses. Ignoring clauses weakens the formula, so refuting the selected
   clauses suffices. A satisfying assignment for this relaxation cannot
   establish SAT for the input.
2. Merge only choices with identical row incidence and identical signed
   exclusion neighborhoods. Check equality after hashing. If both signs
   of a variable occur in rows, keep both as singletons. This preserves
   which rows an assumption covers and which alternatives it blocks.
   Only the search tree is shared. Every original literal gets its own
   reason at replay, including all combinations of aliases.
3. For each row, test neighbors of its first remaining choice against all
   its other choices. A single blocker gives a unit. For rows up to 64
   classes, index the positions blocked by each choice in a machine word.
   Pair each blocker of the first position with a blocker of the first
   remaining position. A cover gives a binary clause. Apply whole classes
   of proved exclusions between batches, so no lemma in a batch can supply
   its own justification.
4. When a sweep stalls, condition on one choice and branch on uncovered
   rows in order of increasing live size. Try up to three further choices
   for the first row and one for the other probes. A failed child disqualifies
   every row requiring that same child **at this path and depth**. This saves
   work without asserting a learned clause. A successful child can supply
   a reusable negative unit or pair even if a sibling defeats the tree.
5. To prove the disjunction of the negations of path `P`, assume all of
   `P`. For every literal `b` in the witness row, cite an earlier unit,
   binary exclusion with a member of `P`, or child clause for `P + b`.
   Each cited clause now forces `b` false. If `-b` is already assumed,
   omit the hint. A path containing `b` covers the row and cannot use it.
   The final hint is the original row, now false. Induction over postorder
   and then over batches establishes RUP. Only the empty path refutes
   the input. Width four bounds the **added clauses**. Original rows can
   be wide, and neither resolution width nor proof depth is bounded by four.
6. A dry replay marks the signed binary pairs actually needed. One more
   DIMACS pass recovers their original IDs. Dense mode uses a one-bit
   triangular request bitmap with rank offsets and an ID per requested pair.
   Sparse mode uses a dictionary. The quadratic array of integer IDs is gone.
   CFI used three input passes in total.
7. For continuation append **every** checked prefix addition as a clause
   in proof order. If the original has `m` clauses and the prefix has `k`
   steps, the appended IDs are `m+1..m+k`. The text LRAT suffix from the
   solver therefore uses the same IDs. Concatenate and replay against the
   **original input**. For SAT, verify the full assignment against that input.
   The optional Atlas backend retains its existing Hall and parity passes.
   There is no automatic conversion from a residual assignment graph into
   parity constraints.

The prototype keeps up to 65,536 rows, one million occurrences and 150,000
active signed slots. It uses dense neighborhoods up to 12,288 slots and
sorted sparse adjacency above that, capped at 12 million binary occurrences
before deduplication. Extraction follows input order. Search limits include
500,000 visits, a deterministic work budget, up to 64 rounds, eight short
pair sweeps of up to 2,048 class pairs, 300,000 expanded steps and 30 million
hint positions. A dense sweep can stop early while deeper search continues
(`sweep_limit`). These limits do not establish a consistency fixpoint.
Use a general solver for a complete decision.

## Prior art and scope

* [Debruyne and Bessière, IJCAI 1997](https://ijcai.org/proceedings/1997/61)
  compare filtering beyond forward checking. Our singles and pairs resemble
  support deletion and path consistency. Our bounded sweeps make no claim
  to enforce full path or singleton arc consistency.
* [Freuder, AAAI 1991](https://cse.unl.edu/~choueiry/Documents/FreuderAAAI91.pdf)
  studies interchangeable CSP values. Here substitution is local to the
  retained relaxation. The dropped clauses can distinguish the twins.
* [Knuth, Dancing Links](https://arxiv.org/abs/cs/0011047) motivates branching
  on the smallest remaining choice set. Overlapping rows here require at
  least one true literal, with no implied exact-cover restriction.
* [Heule and van Maaren, Look-Ahead Based SAT Solvers](https://www.cs.cmu.edu/~mheule/publications/p01c05-lah.pdf)
  cover failed literals and lookahead. Here an entire row supplies the
  branching alternatives, and each successful subtree yields a hinted clause.
* [Jeavons and Petke, Local Consistency and SAT-Solvers](https://arxiv.org/abs/1401.4613)
  connect CSP consistency to negative hyper-resolution on direct encodings.
  That is the closest proof-theoretic comparison. Signed overlap and partial
  extraction here preclude assuming a direct encoding of a binary CSP.

The candidate engineering contribution is the combination of signed
relaxation, checked twin expansion, selective ID recovery and direct LRAT
handoff on these inputs. Priority and broader performance are open.

## Reproduction

Run from the repository root with a seekable, unchanged DIMACS file and
new proof paths. `support` emits JSON. Exit 20 means a proof was generated
and still needs checking. Exit 0 means UNKNOWN. On a miss without additions
there is no new file. Use `scan` instead of a depth for extraction only.

```sh
python3 -B -m np.native_sat.build
g++ -std=c++17 -Wall -Wextra -Wpedantic -O3 np/research/neon/support.cpp -o support
ATLAS_SUPPORT="$PWD/support" python3 -B -m unittest np.research.neon.test_general_support
./support sample.cnf prefix.lrat 3
bin=np/tmp/native-sat-v1
# For a complete proof
"$bin/lrat-check" sample.cnf prefix.lrat
# For an incomplete prefix with at least one step
python3 -B -m np.research.neon.support_cdcl sample.cnf prefix.lrat
python3 -B -m np.research.neon.support_cdcl sample.cnf prefix.lrat \
  --continue-with "$bin/cadical" "$bin/lrat-check" joined.lrat
```

For Atlas use `--atlas` and replace `cadical` with `atlas-sat`. The convenience
handoff checks the prefix, rewrites the input on disk and validates the
result. Its timeout applies to the solver subprocess. These costs are
separate from the standalone search timings.

To reproduce the regression on an idle Linux host, use Python 3.11+,
cgroup v2 with user systemd scopes, enough disk for expanded inputs and
the above native build. The retained CNFs are named by GBD hash under
`np/tmp/blind25/inputs/`. The following commands fetch only the retired
inputs. The census will check both panels against the archived hashes.

```sh
python3 -B -m np.benchmarks.blind25.data --fetch
python3 -B - <<'PY'
import json
from np.benchmarks.blind25.data import cnf
from np.native_sat.public import MANIFEST, cases
pilot = json.loads(MANIFEST.read_bytes())["main2025"]
for entry, (_, _, data) in zip(pilot, cases("main2025", fetch=True), strict=True):
    path = cnf(entry["gbd"])
    if not path.exists():
        path.write_bytes(data)
PY
python3 -B -m np.research.neon.support_census ./support census.json --keep prefixes
systemd-run --user --scope -p OOMPolicy=continue -p MemoryMax=1800000000 \
  -p MemorySwapMax=0 -- nice -n 15 python3 -B -m np.research.neon.support_pairs \
  census.json prefixes pairs.json
```

[Tests](test_general_support.py) exercise all 512 subsets of binary exclusions
between two signed three-choice rows and 120 randomized overlapping signed
formulas against exhaustive assignments. Other cases include complementary
choices, twins with different row memberships, multiple strengthening rounds,
256-literal rows, sparse adjacency, ignored clauses, malformed input, damaged
certificates and original-input verification through both backends.
