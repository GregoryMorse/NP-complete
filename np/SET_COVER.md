# Ranks 11–12: set cover and hitting set

The original **K=12** ordinary-parsimonious milestone covered all 144 cells, comprising 49 direct cells, 87 composed fallbacks and eight identities. Its registry had 67 primitive variants. [Current K=50 ledger](K50_CLOSURE.md).

[Native implementation](set_cover.py), [independent exact maps](set_sizes.py), [tests](tests/test_set_cover.py), and [Lean incidence duality](formal/NPFormal/SetDuality.lean).

`BoundedSetSystem(u, sets, k, kind)` retains indexed equal/empty sets and signed thresholds. Set cover selects at most k indexed rows covering every element; hitting set selects at most k elements meeting every indexed row. Witnesses are complete membership vectors. Empty cover rows are optional choices subject to k; an empty hitting constraint is impossible. No maximal/minimum-only witness convention is used.

## Direct maps and exact formulas

- **SC01, both directions:** transpose the incidence matrix, preserve k and the membership vector. Output u'=t,t'=u,I'=I, maximum row size'=maximum source frequency, maximum frequency'=maximum source row size. Empty output rows count source elements occurring in no set. Transposing twice restores the normalized indexed input, including zero dimensions. The Lean relation-level proof covers both directions.
- **SC02, each domain→binary ILP** uses the guards and size vectors below. In the live branches it keeps the distinct inclusion-minimal obligation supports in first-occurrence order and preserves the membership word. At zero budget with no obligations, the sole source word is all false and maps to the empty target word.
- **SC03, vertex cover→set cover/hitting set:** cover uses one universe element per edge and one indexed set per vertex containing its incident edge IDs. Hitting uses vertices as elements and endpoint pairs as indexed sets. Preserve k and vertex membership. Set-cover output (u',t',I')=(e,v,2e); hitting output (v,e,2e). Maximum degrees and isolated vertices determine remaining exact profile fields. Isolated vertices remain countable optional selections.

All other ordered cells reuse certified primitive maps through explicit route programs. These are count-tested baselines, not globally optimal literature certificates.

## Lean incidence and dense ILP proofs

The six SC01–SC03 primitives have typed witness bijections. The two ILP adapters share the same incidence-column proof. Hitting Set applies it to the transpose, which preserves the total number of incidences. Vertex Cover uses the ordered edge inventory and keeps one selection bit per vertex, including isolated vertices. The same proof gives two incidences per edge in either orientation. [Typed proofs](research/set_cover_ilp/SetCoverILP.lean).

The active-budget output attains the simultaneous minimum in the class that
keeps the original selection coordinates and the budget inequality. It allows
any equivalent positive coverage system with one independently equivalent
inequality per support. The distinct minimal supports force the row count.
The empty selection forces each coverage RHS below zero, and selecting one
incident coordinate forces its coefficient to be negative. Summing these
row bounds proves minimum nonzeros. The budget row gives the signed field
lower bounds, and the reduced row count gives the dense payload minimum.
Joint encodings and replacement budget inequalities have separate obligations.

The dense bit length is polynomial in the declared dimensions and signed bound width. Binary-declared Hitting Set has a stronger limitation when unused labels stay implicit. With an $n$-element universe, no listed sets and budget $n-1$, exactly $2^n-1$ full selection vectors are valid. For $n\ge 2$, complementing the source bits gives an ordinary bijection to a one-row negative OR target and attains the exact minimum of $n+1$ payload bits. A free tag gives a factor-two witness codec at the strict-division minimum of $n+2$ bits. Both lower bounds range over all dense Boolean ILP outputs, so they rule out polynomial-size dense outputs for these counting contracts when the source has $O(\log n)$ serialized bits. The zero-payload true ILP suffices for decision on the same family. [Capacity proof](research/set_cover_ilp/SparseCountCapacity.lean) · [Lean receipt](results/set-cover-sparse-count-lean.json).

The focused replay audits 183 declarations and compares 256 cases across six direct adapters and 36 registered exact routes. It exhausts the target inventory on 206 cases. All 56 direct cases also compare the symbolic and independently computed parameter vectors with Python. Nineteen SC02 fixtures save 33 ILP rows against the original uncompressed compiler. [Replay driver](research/set_cover_ilp/verify.py) · [Receipt](results/set-cover-ilp-lean.json).

### Minimum equivalent coverage obligations

The shared Lean compiler keeps the distinct inclusion-minimal obligation
supports, the original selection coordinates, and the same signed bound.
It preserves every membership word. Its universe size and incidence count
are simultaneously minimum among positive obligation systems that preserve
the whole coverage predicate on those coordinates.

A positive obligation follows from a positive conjunction exactly when
some original support is contained in it. The complement of its support
tests this condition. Applying the implication in both directions forces each
minimal support to occur verbatim in every equivalent system. For example,
the closed-neighborhood instance of a triangle goes from three obligations
and nine incidences to one obligation and three incidences at the same
budget. The registered Dominating Set and SC02 adapters use this compiler.
This support argument instantiates the classical uniqueness of the prime
monotone CNF. [Eiter, Gottlob and Makino, *New Results on Monotone Dualization
and Generating Hypergraph Transversals*, §1](https://arxiv.org/abs/cs/0204009).
In sparse Set Cover, an absent element gives an empty support that subsumes
all others. Python detects it by counting the populated element columns, with
no scan of the declared universe. The promotion replay checks both boundary
signs on all 245 affected routes, including 12 with count recovery.
[Lean compiler and optimality proof](research/set_cover_ilp/MinimalCoverage.lean) · [Route replay](results/coverage-promotion-routes.json).

### Budget and constant guards

The registered dispatcher has four cases, tested in the order shown. Here
`n` is the source selection width, `q` is the number of distinct minimal
supports, `j` is their incidence count, and `b` is the signed width of the
budget. The vector lists variables, rows, nonzeros, coefficient bits, RHS
bits and dense integer payload.

| Condition | Exact size vector |
|---|---|
| Negative budget, empty obligation, or zero budget with any obligation | `(0, 1, 0, 1, 1, 1)` |
| Zero budget with no obligations | `(0, 0, 0, 1, 1, 0)` |
| Budget at least `n` | `(n, q, j, 1, 1, (n+1)q)` |
| Active positive budget | `(n, q+1, j+n, 2, b, (2n+b)(q+1))` |

Lean proves the dispatcher has ordinary witness inverses and never exceeds
the preceding fixed-budget compiler in any size coordinate. The two
constant branches attain the dense ILP format minima under decision and
exact counts. The contradiction also attains the minimum under any
positive uniform divisor. The vacuous-budget branch attains its minimum
among positive coverage systems with independently equivalent inequalities
on the original coordinates.
[Dispatcher, parameters and bounds](research/set_cover_ilp/GuardedCoverage.lean).

For three indexed sets where either of the first two covers the only
element and the third is empty, budget three allows six membership
words. The dense integer payload falls from 18 bits to four, and
enumeration recovers all six words in both directions.

For the zero-budget singleton, a single free Boolean bit attains the
strict-division size minimum with divisor two. The exact zero-variable
layout dominates that strict alternative. The Lean fixtures check both
counts on the same positive input.
[Count-contract proofs](research/set_cover_ilp/GuardedExtremes.lean) · [Lean receipt](results/set-cover-sparse-count-lean.json).

## Native algorithms and verification

Search represents each uncovered requirement as a bitset of candidate selections. Choose a minimum-support requirement, branch include/exclude, and reject unsupported requirements or exhausted budgets. Once all requirements are covered, enumerate bounded free completions; counting aggregates those completions with binomial sums and memoizes residual states. Complete source enumeration is independent and uses only the relation predicate.

Tests cover **4,335 indexed-system/k/domain fixtures**: u≤2,t≤4, repeated/empty rows, thresholds −1 through witness dimension+1, both dual directions and ILP targets. Vertex-cover shortcuts cover all graphs through four vertices and boundary thresholds. Every new ordered grid cell gets constant true/false boundary counts, inverse maps and full parameter checks. Larger route endpoint enumerations are not claimed. Free 100-bit selection spaces count as 2^100 without enumerating witnesses.

The early K=12 regression passed 120 tests in 404.45 seconds. The
[canonical Lean receipt](formal/verification.json) and the focused
receipts above document the subsequent proof and implementation checks.
