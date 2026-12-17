# A width-four refutation of the 8,192-variable CFI benchmark

**The original 15,027,328-clause DIMACS has a checked UNSAT proof.**
The standalone [C++ generator](cfi_rup.cpp) took a median 1.978 seconds
over three repeats, with a further 3.975 seconds for independent LRAT
replay. [Download the compressed proof](cfi_original.lrat.xz) or inspect
the [timings and checker output](cfi_bench.json).

The input is `cfi-rigid-s2-0064-04-or_2_shuffle_all.cnf`, GBD
`0ed8c06438673f179985a79b9d6a9fe4` from the 2025 Main Track. This
experiment used a known regression case after examining its structure.
It leaves the [frozen five-engine evaluation](../../benchmarks/blind25/RESULTS.md)
unchanged. The prototype is a specialized, incomplete refuter. It issues
UNKNOWN on a structural miss. There is no claim of a general graph
isomorphism algorithm, novelty, minimum proof size, or competition standing.

## Verify the proof without running the recognizer

Use Python 3.11+, a trusted `lrat-check` executable, and the original
uncompressed [GBD input](https://benchmark-database.de/file/0ed8c06438673f179985a79b9d6a9fe4).
The [replay wrapper](cfi_check.py) checks all three hashes, extracts into
a temporary directory and requires both exit zero and `c VERIFIED`.
It imports no solver or research code. With the project's
[pinned checker](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985),
these commands work from the repository root on Linux. On Windows use
the same Python commands with `lrat-check.exe`.

```sh
python3 -B -m np.native_sat.build --fetch --dependencies-only
python3 -B -c "from np.benchmarks.blind25.data import fetch,locked; g='0ed8c06438673f179985a79b9d6a9fe4'; fetch(g,next(r for r in locked() if r['gbd']==g),True)"
cnf=np/tmp/blind25/inputs/0ed8c06438673f179985a79b9d6a9fe4.cnf
checker=np/tmp/native-sat-v1/lrat-check
python3 -B np/research/neon/cfi_check.py "$cnf" "$checker"
```

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Original CNF | 191,470,778 | `7f0930ded4fc4d1e1d93825b075117ae09b81074baaa785f67640d0b4958840e` |
| Text LRAT | 95,258,903 | `46e7f7ea9b067bef03b15e8d30344495911de75856727f7b5dda10f64547a463` |
| XZ archive | 8,348,012 | `38a018d2d9d5802906cc460016f9543e5dc5bbb505d13ffa472207fd786aa9b2` |

## What worked

The [RR129 recognizer](../../preprocessing/double_matching.py) orients
variables so each long clause is positive and each binary is negative.
Every variable joins two long clauses. The resulting incidence graph is a
doubled complete bipartite graph with 64 vertices per side. Each cell has
two interchangeable literals. In this input no binary exclusion is internal
to a cell. Between two distinct cells there are either zero or all four
exclusions. All cells sharing one endpoint exclude one another.

For a fixed compatible perfect matching there are three choices of nonempty
subset per cell. Thus every such matching contributes exactly 3^64 models
on this encoding. The uniformity check is essential. The more general RR129
encoding can have partially excluded blocks.

The [cell census](cfi_cells.json) tested all 8,128,512 disjoint cell pairs.
3,498,752 were fully excluded and 4,629,760 were unrestricted. All 824
excluded pairs in the first tested matching were fully excluded. Its
remaining 1,192 pairs contributed no exclusions. This explains the 3,296
binary clauses observed in that particular matching.

### The two local rules alone stalled

[Raw run](cfi_support.json) · [Bitset code](cfi_support.py)

| Stage | Surviving choices | Row width histogram | Distinct exclusions | New pair exclusions |
| --- | ---: | --- | ---: | ---: |
| Raw fixed point, original variables | 8,192 | 128 rows of width 128 | 15,027,200 | 0 |
| After Hall pruning, original variables | 512 | 128 rows of width 8 | 33,536 | — |
| Same residual, cells | 256 | 128 rows of width 4 | 8,384 | 7,552 |

For a candidate x, the first rule checks that every row contains a
compatible value. The second requires a common support in each row for
every compatible pair x,y. These are support tests without color
multiplicities. They do not implement full counting Weisfeiler–Leman
refinement. The raw scan found no deletions. Its binary relaxation is
satisfiable by setting every oriented literal false. No long clause became
binary, so the SCC check had no positive clauses to process. The packed
matrix is exactly 8 MiB. The Python process peaked at 44 MiB RSS, including
temporary structures. It spent 20.13 s reading and hashing, 0.26 s on the
unary pass and 2.26 s on the pair pass.

### Hall witnesses expose two short endings

[Witnesses](cfi_hall.json) · [Residual](cfi_residual.json) · [Parity core](cfi_affine.json)

Condition on one cell, restrict all row domains by its exclusions and
check whether the remaining bipartite assignment problem has a perfect
matching. Failure gives a set S of rows with fewer than |S| possible
columns. The verifier recomputes the union of the neighborhoods and its
cardinality for each witness. It applies all deletions in a round at once.
The three rounds removed 2,432, 1,312 and 96 cells, leaving 256. The
surviving domains partition into 16 groups of four identical four-column
sets. Each side has 64 vertices.

* One pair pass on this residual found 7,552 additional incompatible
  cell pairs. Reapplying the unary rule removed 16, 24, 44, 76 and 60 cells,
  leaving 56 empty rows. The contradiction comes from empty rows.
* Alternatively, label each row's four surviving cells 0 through 3 in
  column order. Every permitted pair of labels gives a four-bit valuation.
  There are 952 nonzero parity masks constant on their respective allowed
  tables. Twelve implied equations XOR to `0 = 1`. The [small checker](cfi_affine.py)
  tests the twelve equations on every permitted pair and cancels all
  coefficients. The parity certificate depends on the verified Hall
  reductions.

### The standalone LRAT proof takes a shorter route

[Python generator](cfi_lrat.py) · [Proof statistics](cfi_lrat.json) · [C++ generator](cfi_rup.cpp)

The crucial change is to condition on a root choice **before** seeking a
row with no support. The proof search orders uncovered rows by remaining
width, tries each compatible cell in a candidate row, and stops a branch
when any original row has no support. A failed child disqualifies both
rows containing that child for the current depth budget. Iterative
deepening closed 63 root cells with two additional choices and one with
three. The two literals in each cell share the search plan. Proof emission
expands both separately.

For a path P of selected signed literals, derive the clause consisting of
their negations. Falsifying this clause asserts all of P. For each of the
128 literals b in the chosen long clause, cite either an original exclusion
with a literal of P, or the already proved child clause for P extended by b.
Either reason forces b false. Cite the original long clause last to produce
a contradiction. This takes exactly 129 hints per addition. The empty path
gives the empty clause. A path is a conjunction of choices and the
derivation covers every child of a selected row. A lone implication
from a literal to its complement would only exclude that literal.

| Added clause width | 0 | 1 | 2 | 3 | 4 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Additions | 1 | 128 | 5,116 | 79,448 | 2,288 | 86,981 |

The trace has no extension variables, RAT steps, or deletions. The only
wide clauses are original premises. Neither the Hall certificate nor the
parity reduction needs to be trusted by the LRAT checker. The Python and
C++ generators produced identical bytes. Both use a separate packed
triangular table of original clause IDs, about 128 MiB at 8,192 variables.

## Reproduce the timing and diagnostics

The server used Linux, GCC 11.5.0, Python 3.12.7 and one low-priority
process at a time. Three repeated C++ runs under a 1.8 billion byte
cgroup cap took 1.936, 1.978 and 1.993 s from process launch through proof
output. Replays took 3.971, 3.981 and 3.975 s separately. Peak generator
RSS was 141,942,784 bytes and peak generator cgroup memory was 243,580,928
bytes. Files were cached. These are repeat measurements of one case.
255 satisfiable signed and shuffled small controls returned UNKNOWN. The
one unsatisfiable control yielded a verified proof. A damaged proof was
explicitly rejected. The independent Python implementation took 51.4 s.

Build and run with the above `cnf` and `checker` variables. Use fresh proof
paths. Exit 20 means a refutation was generated. Exit 0 means UNKNOWN.

```sh
g++ -std=c++17 -O2 -Wall -Wextra -Wpedantic np/research/neon/cfi_rup.cpp -o cfi-rup
./cfi-rup "$cnf" fresh.lrat
"$checker" "$cnf" fresh.lrat
python3 -B -m unittest np.research.neon.test_cfi_support np.tests.test_double_matching
python3 -B -m np.research.neon.cfi_support "$cnf"
python3 -B -m np.research.neon.cfi_cells "$cnf"
python3 -B -m np.research.neon.cfi_hall "$cnf" --verify np/research/neon/cfi_hall.json
python3 -B -m np.research.neon.cfi_residual "$cnf" np/research/neon/cfi_hall.json
python3 -B -m np.research.neon.cfi_affine
python3 -B -m np.research.neon.cfi_lrat "$cnf" python.lrat
```

The optional [timing runner](cfi_bench.py) requires Linux cgroup v2 with
user systemd scopes. Run `python3 -B np/research/neon/cfi_bench.py ./cfi-rup "$checker" "$cnf"`
on an idle machine. It checks all three rebuilt proof hashes, runs the
external checker and exercises the small controls.
