# Checked graph masks and exact ILP reductions

Snapshot: 2026-11-05. The six V03/V03U subset-to-ILP adapters now use a checked
greedy improvement over the prefix reference. The problem inventory and selected
50 relations are unchanged. [Underlying rows and field frontier](SUBSET_POLARITY.md).

## Selection and guarantees

The existing compact boundary and cardinality-only policies run first. With a
retained cardinality row and a nonempty conflict graph, both coefficient fields
are two bits. A balanced prefix has a one- or two-bit RHS. When it already has
one bit, it is retained. Otherwise the selector runs minimum-current-degree
independent-set construction twice, with ascending and descending label ties,
and uses the longer hint (ascending on equal length).

For cover rows, take k hinted vertices. For other rows, leave n-k hinted vertices
unflipped. The proposal must contain exactly k selected Boolean coordinates and
must leave no positive edge RHS. Only a passing proposal replaces the prefix.
The checks do not assume that greedy finds a maximum independent set.

[Python policy](encodings/subset_masks.py), [direct emission](transforms/subset_ilp.py)
and [ordinary XOR codec](encodings/ilp_polarity.py) share no solver or intermediate
ILP construction. The lazy heap takes O((n+q) log(n+q)) operations and O(n+q)
storage for a nonempty conflict graph. A clique source also enumerates its
conflicts. This is an operation analysis in the stated graph parameters; the
Lean machine-time refinement remains open. Resolved cases skip hint allocation.

[SubsetChecked](formal/NPFormal/SubsetChecked.lean) proves both ordinary witness
inverses and exact counts for every proposed mask. Its output dominates the
prefix in N/M/NNZ, both fields and dense payload. Accepted proposals attain the
simultaneous fixed-row mask-class optimum. The payload bound against the literal
reference and the unit-mode two-bit field capacities are inherited. The complete
cardinality-only Pareto frontier is retained. No general optimal-mask finder,
strict-factor minimum or solver speedup follows.

`mask_strategy='prefix'` retains the unregistered reference. Registered options
explicitly select `checked-greedy`; no duplicate primitive IDs were introduced.

## Exact parameter accounting

Let A indicate a retained cardinality row, S be the selected mask, T=|S|,
q11 count conflicts wholly in S and q00 count conflicts wholly outside S.
For an ordinary row output:

~~~text
N = n                     M = q+A               NNZ = 2q+A*n
b_A = 2 iff [A and (T<n for cover, T>0 otherwise)]
            or [q>q00 for cover, q>q11 otherwise]; else 1
b_R = max(2 if [q11>0 for cover, q00>0 otherwise] else 1,
          signed_width(k-T for cover, T-k otherwise) if A else 1)
payload = N*M*b_A + M*b_R                       witness_bits = N
~~~

Resolved false and unique cases retain the explicit constant vectors in
[SUBSET_ILP](SUBSET_ILP.md). A successful proposal has T=k; other T values follow
the existing prefix policy. The q11/q00 statistics are computed directly from
the actual selected vertex set, using source nonedges for clique. The predictor
does not emit an ILP. [Generic vector proof](formal/NPFormal/SubsetMaskBounds.lean).

Equal n,m,k and even equal solution counts do not determine the result. The
13-vertex control and a relabeling both have 28 source witnesses, but their
default fields differ. Exact formulas therefore retain the source-shape inputs.

## Optional checked optimality certificates

[check_independence_certificate](graph_certificates.py) checks an r-element
independent witness and a partition of every vertex into r clique classes.
Every independent set meets each class at most once, proving alpha=r. The Lean
[checker equivalence and bound](formal/NPFormal/CliquePartitionCertificate.lean)
hold for arbitrary typed symmetric graphs, including the empty graph.

The certificate gives the complete independent/cover cardinality spectra.
`certified_polarity_mask` constructs the matching masks. With a conflict and a
retained cardinality row these attain every size coordinate in the fixed-row
switching class. Without conflicts they provide a one-bit RHS; the registered
two-form portfolio supplies the complete coefficient/RHS frontier. These are
supplied certificates, with no promise that every graph has a matching one.

The positive control has 13 vertices, 21 conflicts and a seven-vertex independent
witness with seven clique classes. Both greedy orders find only six vertices.
Source, prefix and certified-mask outputs each have 28 models; dense payload is
616 bits for the default and 594 with the certificate. The three equivalent
source-domain cases are in [the portable library](fixtures/ilp_polarity.json).
The [explicit witness and partition](research/polarity_followup/positive_greedy_counterexample.json)
remain available. This control prevents a universal greedy-optimality claim.

## Validation and scope

- 6,822 construction profiles check matrices, both typed witness inverses,
  proposal bits, both hint orders, eligibility and source-shape statistics.
  There are 1,345 strict payload savings over the compact identity reference,
  including 1,190 positive profiles.
- Every one of 22,809 small masks checks acceptance and fallback. The default
  fixes all 147 small prefix misses; the larger control above still fails.
- 2,347 certificate profiles contain 39 accepted and 2,308 rejected certificates;
  294 constructed masks check 2,218 complete target valuations.
- All 30 polarity and 16 certificate/OR corruptions must be rejected. Seven new
  [Python methods](tests/test_checked_masks.py) independently check naive hint
  orders, all small fixed-row optima, complete models, malformed encodings,
  lazy boundaries, the positive failure and exact/strict OR counts.

The finite implementation comparisons supplement arbitrary-size Lean proofs.
They do not formally verify Python. [Build evidence](formal/verification.json),
[runtime evidence](results/verification.json), [remaining k=50 work](K50_CLOSURE.md).
The arguments are elementary; mathematical novelty and competitive speedups are
not claimed.
