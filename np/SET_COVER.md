# Ranks 11–12: set cover and hitting set

The active ordinary-parsimonious square is now **K=12: all 144 cells**, comprising 49 direct cells, 87 explicitly composed fallbacks and eight identities. The registry contains 67 primitive variants (55 bijective, 12 decision-only). [First-25/all-899 audit](PARSIMONY.md).

[Native implementation](set_cover.py), [independent exact maps](set_sizes.py), [tests](tests/test_set_cover.py), and [Lean incidence duality](formal/NPFormal/SetDuality.lean).

`BoundedSetSystem(u, sets, k, kind)` retains indexed equal/empty sets and signed thresholds. Set cover selects at most k indexed rows covering every element; hitting set selects at most k elements meeting every indexed row. Witnesses are complete membership vectors. Empty cover rows are optional choices subject to k; an empty hitting constraint is impossible. No maximal/minimum-only witness convention is used.

## Direct maps and exact formulas

- **SC01, both directions:** transpose the incidence matrix, preserve k and the membership vector. Output u'=t,t'=u,I'=I, maximum row size'=maximum source frequency, maximum frequency'=maximum source row size. Empty output rows count source elements occurring in no set. Transposing twice restores the normalized indexed input, including zero dimensions. The Lean relation-level proof covers both directions.
- **SC02, each domain→binary ILP:** use one negative coverage row per obligation, RHS −1, and one positive cardinality row with RHS k. Cover has n'=t,q=u; hitting has n'=u,q=t. Exact m'=q+1,nnz'=I+n'; b_A=2 iff n'>0 else 1, b_rhs is the actual signed width of {−1 (q times),k}. Dense payload n'm'b_A+m'b_rhs. Full witness identity; no circuit or intermediate problem is constructed.
- **SC03, vertex cover→set cover/hitting set:** cover uses one universe element per edge and one indexed set per vertex containing its incident edge IDs. Hitting uses vertices as elements and endpoint pairs as indexed sets. Preserve k and vertex membership. Set-cover output (u',t',I')=(e,v,2e); hitting output (v,e,2e). Maximum degrees and isolated vertices determine remaining exact profile fields. Isolated vertices remain countable optional selections.

All other ordered cells reuse certified primitive maps through explicit route programs. These are count-tested baselines, not globally optimal literature certificates.

## Native algorithms and verification

Search represents each uncovered requirement as a bitset of candidate selections. Choose a minimum-support requirement, branch include/exclude, and reject unsupported requirements or exhausted budgets. Once all requirements are covered, enumerate bounded free completions; counting aggregates those completions with binomial sums and memoizes residual states. Complete source enumeration is independent and uses only the relation predicate.

Tests cover **4,335 indexed-system/k/domain fixtures**: u≤2,t≤4, repeated/empty rows, thresholds −1 through witness dimension+1, both dual directions and ILP targets. Vertex-cover shortcuts cover all graphs through four vertices and boundary thresholds. Every new ordered grid cell gets constant true/false boundary counts, inverse maps and full parameter checks. Larger route endpoint enumerations are not claimed. Free 100-bit selection spaces count as 2^100 without enumerating witnesses.

This stage's regression had **120 tests passing** in 404.45 seconds. The [current Python evidence](results/verification.json) and [Lean scope](formal/README.md) cover subsequent work; the Lean core now checks 187 declarations and 73,954 cross-language valuations.
