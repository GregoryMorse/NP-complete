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

cannot overflow on a valid source tour. Add the P selected edge weights as binary words using fully defined XOR/AND/OR full adders. Invalid edge sets can overflow, but they already violate the degree constraints; they cannot become accepted witnesses. Final carry bits are still defined uniquely.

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

`auto` minimizes emitted literal occurrences among these two implemented forms: choose the counter for raw SAT from v=8, and for <=3-SAT from v=6; use direct below. This is a local size certificate, not a global solver-performance or literature-optimality claim. Both alternatives remain relevant to other objectives. For raw CNF the literal difference, divided by v, is `(v^3-4v^2-41v+120)/2`, positive and increasing from v=8; after degree width splitting it is `(v^3+8v^2-113v+180)/2`, positive and increasing from v=6. The smaller integer cases are checked directly.

## Complete emitted-size formula

Let H=(v-1)^2 for v>=6, otherwise H=0. Let G_d,M_d,L_d be the chosen degree vector above; R=v-1 when H>0, else 0. Let arithmetic be active iff B<v(2^b_w-1), with A=P W, C=W-1, Z=W-popcount(B) when active and all three zero otherwise. Let S be zero for raw SAT; for <=3-SAT use the chosen S_d plus H(v-2) for reachability OR-clause splitting. Then

```
n_t = P+1+G_d+vH+5A+C+S
m_t = 1+M_d+H(4v-2)+R+17A+3C+Z+3S
L_t = 1+L_d+H(10v-6)+R+45A+7C+2Z+6S.
```

The extra one is the shared false bit and its unit clause. Each full adder has five variables, seventeen clauses and forty-five occurrences. Raw maximum width is v+1 for v>=6; otherwise three when arithmetic is active or v>=4, and one in the remaining v=3 vacuous-budget case. For <=3-SAT take its minimum with three. For v<3 emit the fixed zero-variable CNF containing one empty clause: zero models.

Identifier widths are max(1,bit_length(n_t)); witnesses contain n_t bits. The full symbolic maps and executable expression checks cover every destination field. With the automatic degree policy, emitted objects are O(v^3+v^2(b_w+log v)); Python bit-operation/serialization costs and input b_B reading remain separate. This is polynomial in declared bit length, not in a numeric weight magnitude.

## Validation and reuse

- Full-adder truth table: every input has exactly one target completion. Word additions/comparisons and both exact-two encodings have independent small exhaustive checks.
- All 1,024 three-vertex two-bit-weight/four-bit-budget cases, both SAT targets; all 384 four-vertex binary-weight/budget cases.
- Both degree forms and both targets through six-vertex complete instances, including rejection of two disconnected triangles; canonical tour counts are compared with independent permutations.
- Zero/max budgets, tiny graphs, signed-width validation, 128-bit weights and linear bit-growth checks; higher-order maps and witness inverses supplement bounded counts.

Composed TSP->DHC/UHC uses T01-sat followed by H03/H06. For v<3 both targets are empty. Otherwise let N_c,M_c,L_c be T01's raw CNF vector. The final vectors are `(3N_c+42L_c-32M_c+17, 6N_c+87L_c-66M_c+34)` for DHC and `(9N_c+126L_c-96M_c+51, 12N_c+171L_c-130M_c+68)` for UHC. These are explicit tested fallbacks; they can be large, and are not claimed smallest known. End-to-end target enumeration is limited to tiny/vacuous-budget cases, with larger validity inherited from the primitive bijection proofs and tests.
