# Overlapping pair symmetries on retired formulas

The [pair compiler](../../native_sat/rewrite/PAIRS.md) emitted a checked
proof on a padded two-million-clause control. It proposed **zero accepted
rewrites on eight retired competition formulas**. On six, no nonidentity
signed permutation of used variables preserves the clause set. On the
other two, every comparison in this specific family of full tail actions
must tie on every satisfying assignment. We kept the large scan opt-in.

## Where the scan went

These are all the `allowable-seqence` and `sorting-networks` inputs from
the frozen 1.1 and 1.2 panels. The [unscored measurements](pair_audit.json)
use the native `pairs` command with a 60 s safety limit and no CDCL on
these eight files. Index time covers allocation, sorting each clause,
validation and insertion. Total time also includes process launch, parsing
and proposal search. The final column counts used variables in colour
classes of size at least two after at most 32 rounds.

| GBD prefix | Family | Literals | Index ms | Total s | Peak MiB | Ambiguous |
|---|---|---:|---:|---:|---:|---:|
| `ca18feb7` | Allowable sequence | 6,907,547 | 276.3 | 0.719 | 235.3 | 0 |
| `c15b09b9` | Sorting networks | 9,001,150 | 441.0 | 1.057 | 305.4 | 0 |
| `d5949f26` | Allowable sequence | 1,707,844 | 45.6 | 0.165 | 61.6 | 0 |
| `bfc825d1` | Sorting networks | 8,208,970 | 387.4 | 0.956 | 275.2 | 238 |
| `a78606fd` | Allowable sequence | 2,714,734 | 71.0 | 0.260 | 92.0 | 0 |
| `67133027` | Sorting networks | 5,315,679 | 241.8 | 0.607 | 196.2 | 72,284 |
| `aa62e8cb` | Allowable sequence | 10,321,438 | 426.4 | 1.124 | 329.5 | 0 |
| `4430d350` | Allowable sequence | 27,893,606 | 1225.5 | 3.011 | 935.7 | 0 |

All exceed the old 1.2 million literal limit. Even the shortest full
scan exceeded the automatic 90 ms discovery budget on this host. There
is no timing comparison with the former index on this panel.

## What rules out a useful pair ordering here

1. **Signed colours.** [The independent diagnostic](pair_colours.cpp)
   sorts literals and removes exact duplicate clauses before refining.
   Initially all literals have colour zero. Each update uses the old
   colours of a literal and its opposite plus a commutative sum of
   incident clause signatures. Each signature uses the width and a
   commutative sum over signed literal colours. A signed automorphism
   preserves each update by induction. Arithmetic modulo 2⁶⁴ can hide a
   difference through a collision, but it cannot split an orbit. We
   group variables by their unordered pair of colours. In six files
   those pairs are all distinct, and the two signs differ for every
   used variable. That forces identity. The [round records](pair_colours.json)
   store round number, used variables, variables in classes of size ≥2
   and ≥3, largest class and count with identical sign colours.
2. **Restrict to odd order.** On the two remaining files, every odd-order
   permutation acts trivially on an invariant class of size one or two.
   It cannot flip a fixed variable either. Assign those literals distinct
   fixed labels and refine the remaining variables again, keeping all
   incident clauses. This preserves every odd-order automorphism.
   On `67133027` the candidate set shrank from 108 to 36. On
   `bfc825d1` it stayed at 36. The [residuals](pair_odd.json) contain
   all 84 and 96 incident clauses, respectively. In each class every
   variable is a copy of the same outside bit or the OR of the same
   three outside bits. [Tests](test_pairs.py) check both directions
   of every definition. Swapping copies within a class really is a
   clause symmetry, but it fixes every model.
3. **Why that covers the compiler.** The first full pass includes every
   transposition (1,j) for 2 ≤ j < n with n ≥ 4. These generate all
   permutations of the tail, in particular every three-cycle. Each
   payload variable moves under some three-cycle. A spoke has one tail
   endpoint. A pair within the tail has two, and a third label can
   always be chosen. Distinct unordered pairs use distinct variables.
   Consequently the entire payload lies inside the odd-order candidate
   set, even though each individual swap has order two. Every swap
   leaves all outside inputs fixed, so the defining clauses force all
   payload values to stay fixed as well. The exchanged keys tie.
   [Lean](../../formal/NPFormal/StabilizerPrefix.lean) proves the last
   implication given the defining rows and support conditions. The
   data extraction and three-cycle support argument are separate.

This conclusion concerns these clause sets and this action with a
fixed anchor. Other permutations, symmetries exposed by simplification,
and the effect of redundant clauses on CDCL remain open.

## Positive and negative controls

The positive control embeds the two-colouring of K₆ without a monochrome
triangle, plus every positive binary pair among 2,001 unrelated variables.
This gives 2,001,040 clauses and 4,002,120 literals. Ten exchanges touched
320 clauses in total and produced 1,309 LRAT additions, 123 new variables
and 22 retained order clauses. CaDiCaL solved the rewrite. The joined
76,685-byte LRAT proof checked against the original in 0.535 s. A final
clause `1 16 0` in the negative control forces a missing image. The
compiler declined the proposal and left the prefix empty.

## Reproduction

The Linux run used GCC 11.5, GNU time and a 1,800,000 KiB address-space
limit, one diagnostic at a time. Use the repository's [pinned CaDiCaL
3.1.0 and LRAT checker](../../native_sat/README.md). Place expanded
inputs named `<GBD ID>.cnf` in CACHE. Both scripts check the frozen hashes.
Use a fresh output directory for the two colour records.

```sh
ulimit -v 1800000
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic np/native_sat/rewrite/rewrite.cpp -o rewrite
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic np/benchmarks/atlas13/pair_colours.cpp -o colours
python3 np/benchmarks/atlas13/pair_audit.py ./rewrite ./cadical ./check CACHE
mkdir records
python3 np/benchmarks/atlas13/replay_colours.py ./colours CACHE records
python3 -m unittest np.benchmarks.atlas13.test_pairs np.tests.test_native_pairs
cd np/formal
lake build NPFormal.StabilizerPrefix
lake env lean NPFormal.lean
```

The two colour files reproduced byte for byte. Timings and executable
hashes are environment dependent. No input from the [long evaluation](LONG.md)
was used.
