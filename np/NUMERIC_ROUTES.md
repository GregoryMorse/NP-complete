# Typed numeric routes

The route compiler takes a sequence of witnessed reductions whose endpoint
types agree. It evaluates each stage's multiplicity on the intermediate
instance produced by the preceding stage. Lean proves that the product of
these factors is the size of every composed witness fiber and that division
recovers the source count. When the product is one, the compiler gives an
ordinary witness bijection. [Generic route proof](formal/NPFormal/ReductionRoute.lean).

The numeric registry generates 17 exact compositions among SAT, 3SAT,
Subset Sum, Partition, Knapsack and binary ILP. The generator checks each
stage's registered name, constructor options, endpoints and counting
contract. A dependent subtype checks the width-three boundary. The
canonical verifier regenerates the Lean source and checks that all generated
routes, factor theorems and witness maps were included in the axiom audit.
The existing formula ledger evaluates each output size on the actual
intermediate instance. [Generator](formal/generate_numeric_routes.py) ·
[Formula ledger](REDUCTION_FORMULAS.md).

The width-three endpoint is shared with the SAT prefix compiler and the
Hamiltonian position encodings. It retains the declared variable
universe, signed clauses and their order. The typed subset restricts each
row to width at most three. A second generator certifies six registered
routes from directed or undirected Hamiltonian Cycle to Subset Sum,
Knapsack and normalized Partition. It checks the registry options for
the canonical position layout and the inlined prefix encoding.
The Partition step materializes the incoming coefficient array. For
feasible nonempty positive input it skips the zero-weight codec.
Lean proves equality with the ordinary Partition map and verifies the
witness bijection for the shorter computation.
[Width adapter](formal/NPFormal/TypedCNF.lean) ·
[Graph route generator](formal/generate_graph_routes.py).

The separately exercised traversal compositions keep every orbit tag.
Directed unrooted traversals divide by the source order \(n\).
Undirected rooted traversals divide by two and unrooted traversals
divide by \(2n\). The small false cases use factor one. The following
3SAT-to-Subset Sum stage has factor one. Replay checks 54 exact and
tagged profiles through graph order three, all source functions there,
and full target assignments on the 28 profiles with at most eight
target bits. It compares the encoded image and the decoded source/tag
on wider targets. The three explicit tagged compositions have separate
registry-matched steps and do not add new route-table rows.
[Typed graph proofs](formal/NPFormal/Hamiltonian/TypedGraphRoutes.lean).

There is a separate raw SAT-to-Partition construction. It divides by two
for nonempty positive targets and by one for the empty target. The
ordinary route uses first-bit normalization instead and attains an exact
bijection. Both constructions share the same emitted weights. [Numeric
routes proof](formal/NPFormal/Numeric/NumericRoutes.lean).

For SAT to Partition, let \(A=2n+mq\) count Subset Sum items and
\(B=\max(1,(q+2)(m+n))\) bound both unsigned fields, where \(q\)
is the positional slack width. The composed dense Partition payload
is bounded by \((2A+2)(4A+2B+2)\) and by \(32(n+m+k+2)^4\),
with \(k\) the largest raw clause length. The same bounds apply to
raw division and normalized exact counting. These are encoded-size
bounds. Machine runtime requires a separate argument.
[Composed bounds](formal/NPFormal/Numeric/NumericRouteBounds.lean).

Replay compares 51 profiles against the actual Python registry, including
empty true and false cases and satisfiable sources with multiple witnesses.
It compares every emitted field and both directions where targets have
at most eight witness bits. For the two wider profiles it compares every
source and its encoded target. The replay covers 154 source worlds and 438
target worlds and rejects a corrupted factor. This evidence covers composition
and witness semantics. Route-optimality, machine runtime and the rest of the
50-problem grid have independent obligations. [Canonical receipt](formal/verification.json).
