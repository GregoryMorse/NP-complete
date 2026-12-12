# T01: bit-aware parsimonious TSP to SAT and <=3-SAT

T01 implements the missing outgoing arithmetic map for ranked problem 5. K=5 now has all 25 bijective cells under the reviewed-composition policy: 19 direct cells, five composed fallbacks and one checked zero-hop TSP identity. The primitive registry contains T01-sat and T01-3sat. [Complete formula records](REDUCTION_FORMULAS.md) and [composed maps](routes.json) remain separate from efficiency optimality claims.

The source is complete symmetric TSP with nonnegative unsigned b_w-bit weights and a separate b_B-bit budget B. A tour has v>=3, starts at 0 and quotients reversal. See [tsp.py](tsp.py), [circuits.py](circuits.py) and the independent [size predictor](tsp_sizes.py). No unary expansion in a weight or budget value is used.

## Witness and connectivity encoding

Introduce one input variable x_{uv} per unordered edge, P=v(v-1)/2 variables. Enforce selected degree exactly two at every vertex. A connected simple degree-two spanning graph is a cycle. Its edge set corresponds to exactly one canonical source tour, so rotation/reversal introduce no multiplicity.

For v=3..5 every degree-two spanning graph is connected, since two disjoint simple cycles would need at least six vertices. For v>=6, define reachability from root 0 for v-1 rounds. The root bit is always true; other initial bits are false. Each update is

```
r[t,u] iff r[t-1,u] OR OR_(w!=u) (x_{uw} AND r[t-1,w]).
```

Assert every final root-reachability bit. All AND/OR outputs have full equivalence clauses. Reachability is computed deterministically from the edge set; it is not a guessed spanning tree or path certificate with multiple choices. Thus it adds no witness multiplicity.

## Arithmetic and comparison

Degree two selects exactly v edges. Hence every nonnegative partial sum on a valid edge set is at most v(2^b_w-1). The accumulator width

```
W=b_w+ceil(log2(v))
```

cannot overflow on a valid source tour. Add the P selected edge weights as binary words using the joint width-three full-adder cell. The three fresh bits record parity, sum and carry and are uniquely determined. An edge mask that overflows must fail the degree constraints.

Compare the sum to constant B using functional high-prefix-equality bits. When a budget bit is zero, an equal higher prefix forbids a one sum bit there. W-1 equality gates and Z=W-popcount(B) binary checks suffice. Padded leading zeros in the declared budget do not require widening the normalized sum. If B>=v(2^b_w-1), omit the arithmetic block entirely: every valid tour meets the budget.

No division parameter, oracle count or arbitrary choice appears in this circuit. A valid source tour uniquely determines every edge bit, constant and gate value. Conversely a satisfying assignment gives a degree-two connected edge set within budget. Decode its cycle from root 0 via its smaller neighbor. Re-encoding recovers the full target assignment, proving both inverse identities.

## Retained degree alternatives and local size policy

For d=v-1 incident inputs, the direct form asserts that deleting any one input leaves some selected edge, and forbids every selected triple. It has no degree auxiliaries. The counter form defines prefix at-least-one and at-least-two bits and forbids overflow to three. Its final at-least-two bit is asserted. Both have unique extensions and are available through `degree_encoding`.

For v>=4, the degree-only raw vectors are:

| Form | Added variables | Clauses | Literal occurrences |
|---|---|---|---|
| Direct | 0 | v[(v-1)+C(v-1,3)] | v[(v-1)(v-2)+3C(v-1,3)] |
| Functional counter | v(3v-8) | v(10v-26) | v(23v-61) |

At v=3 both use six unit clauses and no auxiliaries. For <=3-SAT, direct long positive clauses add S_d=v(v-1)max(v-5,0) prefix variables, 3S_d clauses and 6S_d literals. The counter needs no degree-width splitting.

For one incidence row of arity `d>=2`, the direct raw form simultaneously
minimizes clauses, literal occurrences and maximum width among exact CNFs
using only the `d` named inputs. A clause rejecting the assignment that
selects only input `i` must contain the positive literal of every other
input `j`. Otherwise selecting `i` and `j` would still falsify that clause.
Such a clause rejects only one singleton. A clause rejecting an assignment
that selects three inputs must contain the negation of each of those inputs.
Without one of the negations, dropping that input would give a rejected
assignment selecting two. Such a clause rejects only one triple and accepts
every singleton. The requirements force at least `d+binom(d,3)` clauses and
`d*(d-1)+3*binom(d,3)` occurrences. The direct clauses attain both bounds
and maximum width `max(d-1,3)` for `d>=3`, or one for `d=2`.
This argument concerns an isolated retained incidence row. Sharing clauses
with other graph constraints and using auxiliary bits are separate classes.
Lean checks the clause, occurrence and width minima and the attaining direct
row. Boundary-wise decision and exact counts coincide with no auxiliary bits.
On the nonempty relation this class cannot supply a strict divisor.
[Proof and audit](results/tsp-exact-two-minima-lean.json)

`auto` minimizes emitted literal occurrences among these two implemented forms: choose the counter for raw SAT from v=8, and for <=3-SAT from v=6; use direct below. This is a local size certificate, not a global solver-performance or literature-optimality claim. Both alternatives remain relevant to other objectives. For raw CNF the literal difference, divided by v, is `(v^3-4v^2-41v+120)/2`, positive and increasing from v=8; after degree width splitting it is `(v^3+8v^2-113v+180)/2`, positive and increasing from v=6. The smaller integer cases are checked directly.

## Complete emitted-size formula

Let H=(v-1)^2 for v>=6, otherwise H=0. Let G_d,M_d,L_d be the chosen degree vector above; R=v-1 when H>0, else 0. Let arithmetic be active iff B<v(2^b_w-1), with A=P W, C=W-1, Z=W-popcount(B) when active and all three zero otherwise. Let S be zero for raw SAT; for <=3-SAT use the chosen S_d plus H(v-2) for reachability OR-clause splitting. Then

```
n_t = P+1+G_d+vH+3A+C+S
m_t = 1+M_d+H(4v-2)+R+10A+3C+Z+3S
L_t = 1+L_d+H(10v-6)+R+30A+7C+2Z+6S.
```

The extra one is the shared false bit and its unit clause. Each joint full adder adds three variables, ten clauses and thirty literal occurrences. Raw maximum width is v+1 for v>=6. Below six vertices it is three when arithmetic is active or v>=4, and one in the remaining v=3 vacuous-budget case. For <=3-SAT take its minimum with three. For v<3 the compiler emits the zero-variable CNF with one empty clause, giving zero models.

Identifier widths are max(1,bit_length(n_t)); witnesses contain n_t bits. The full symbolic maps and executable expression checks cover every destination field. With the automatic degree policy, emitted objects are O(v^3+v^2(b_w+log v)); Python bit-operation/serialization costs and input b_B reading remain separate. This is polynomial in declared bit length, not in a numeric weight magnitude.

## Validation and reuse

- Full-adder truth table: every input has exactly one target completion. Word additions/comparisons and both exact-two encodings have independent small exhaustive checks.
- All 1,024 three-vertex two-bit-weight/four-bit-budget cases, both SAT targets; all 384 four-vertex binary-weight/budget cases.
- Both degree forms and both targets through six-vertex complete instances, including rejection of two disconnected triangles; canonical tour counts are compared with independent permutations.
- Zero/max budgets, tiny graphs, signed-width validation, 128-bit weights and linear bit-growth checks; higher-order maps and witness inverses supplement bounded counts.

Composed TSP->DHC/UHC uses T01-sat followed by H03/H06. For v<3 both targets are empty. Otherwise let N_c,M_c,L_c be T01's raw CNF vector. The final vectors are `(3N_c+42L_c-32M_c+17, 6N_c+87L_c-66M_c+34)` for DHC and `(9N_c+126L_c-96M_c+51, 12N_c+171L_c-130M_c+68)` for UHC. These are explicit tested fallbacks; they can be large, and are not claimed smallest known. End-to-end target enumeration is limited to tiny/vacuous-budget cases, with larger validity inherited from the primitive bijection proofs and tests.

## Lean edge-mask and accumulator proofs

The sorted unordered edges of a canonical tour are distinct and have the same weight sum as the cyclic traversal. The edge mask determines the rooted, reversal-canonical tour uniquely. On the target side, even a disconnected degree-two mask selects exactly `v` edges. This supplies the arithmetic bound before a connectivity proof rules out disconnected masks. [Tour mask](research/tsp/SortedTourMask.lean) · [Degree count](research/tsp/DegreeTwoWeights.lean)

For `v>=3` and positive declared weight width `b_w`, the minimum unsigned word width that can represent every tour sum at those parameters is `bit_length(v*(2^b_w-1))`. The bound follows from the edge count and is attained by making every off-diagonal weight maximal. At `v=5` and `b_w=1` this requires three bits. T01 currently allocates four. [Precision proof and replay](results/tsp-sorted-tour-lean.json)

Lean constructs the inverse tour by walking from vertex zero through its smaller neighbor. It proves that the first repeat closes a simple cycle and that connectedness forces the cycle to contain every vertex. The resulting edge-prefix codec preserves cost and proves both inverse identities. Lean also verifies the `v-1`-round reachability bound and the small-order cutoff at six vertices. Replay covers every mask through order five and additional connected, disconnected, and over-budget instances through order eight. The 36 complete target inventories include both SAT widths and all three degree policies. [Inverse proof and replay](results/tsp-tour-decoder-lean.json)

The verified arithmetic suffix converts each lexicographic edge bit to its weighted binary term. Degree two supplies the range premise for interpreting the modular sum as the integer cost. Lean checks the exact suffix dimensions, the width-three bound and the vacuous-budget branch. Replay matched 210 Python clause tapes, including 128-bit weights. [Arithmetic proof and replay](results/tsp-arithmetic-lean.json)

The full T01 compiler combines the exact degree constraints, synchronous reachability and integer budget guards with the canonical tour codec. Both registered target widths have unique full SAT witnesses for each accepted tour. Direct replay checks 116 profiles, 102 complete model inventories and 42,754 clauses. The 47 exact compositions include 43 ranked fallbacks. Each has an accepted and a rejected replay fixture, with complete destination inventories on 69 of the 94 composed profiles. [Both Lean reductions](research/tsp/TourCNF.lean) · [Registered audit](results/tsp-registered-routes-lean.json)

### Sharp round bound for the synchronous layout

On a connected degree-two mask, a vertex at position `i` on the decoded cycle is reached precisely when `min(i,v-i)<=t` in round `t`. Lean proves that `floor(v/2)` rounds are necessary and sufficient when keeping the same initialization, synchronous update and all-reachable assertion. A disconnected mask fails the final assertion at every depth. [Proof and replay](results/tsp-cycle-frontier-lean.json)

For `v>=6`, the compact Lean reference replaces `H=(v-1)^2` with `H=(v-1)*floor(v/2)`. Write `D=(v-1)*(v-1-floor(v/2))` for the number of eliminated nonroot updates. The raw layout saves `(vD,(4v-2)D,(10v-6)D)` variables, clauses and occurrences. The width-three layout saves `((2v-2)D,(7v-8)D,(16v-18)D)`.

When the cost guard is active, each removed accumulator bit saves `(3P+1,10P+4,30P+9)`, where `P=v(v-1)/2`. The compact reference applies both savings and verifies exact witness preservation at both CNF widths. Its replay covers 22 profiles, including 10 complete model inventories and 18 profiles with strict savings. The registered Python constructor still uses the original T01 layouts. [Compact compiler](research/tsp/CompactTourCNF.lean) · [Replay](results/tsp-compact-cnf-lean.json).
