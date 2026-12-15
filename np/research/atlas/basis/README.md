# Computing minimum clause and linear bases

A retained clause can justify a longer clause if all its literals occur in
the longer clause. The compiler first removes tautologies and duplicate
literal positions. The optimization keeps the declared variable universe,
including every free bit. An empty conjunction has all assignments and a
single empty clause has none.

## Scope of the minimum

Let F be the normalized list of clauses. A competing list G on the same
variables must satisfy both conditions.

1. For each clause of F, some clause of G is a subclause.
2. For each clause of G, some clause of F is a subclause.

The second condition permits new clauses, reordered literals and repeated
positions. It is weaker than requiring the competitor to retain a sublist.
The first condition rules out replacing a clause by a consequence justified
only through resolution. For instance, the two clauses `(x ∨ y)` and
`(x ∨ ¬y)` together imply `x`, but neither one alone justifies that unit.

[AtlasBasis](AtlasBasis.lean) processes rows in any order. If a retained row
already justifies the new one, it skips the new row. Otherwise it removes
all rows justified by the new row and inserts it. It proves separation and
coverage after every insertion. Given a surviving row A, choose a row B of
G justifying A. Some survivor C must justify B. Transitivity makes C justify
A, so separation forces C = A. Consequently B and A have the same support,
and distinct survivors need distinct representatives. This argument uses a
preorder and does not require literal lists to be sorted or unique in G.

[AtlasCNF](AtlasCNF.lean) instantiates the result with signed subclauses and
the library's SAT and width-three relations. Both codecs use the original
assignment in each direction. The result minimizes the sum of any
nondecreasing nonnegative function of clause width. Clause count and literal
occurrences are two such prices.

[AtlasPrices](AtlasPrices.lean) proves that a surviving negative input also
occurs in every competitor. Together with the additive bounds this gives
the minima below, with the indicated downstream layouts fixed. Write d for
clause width and m for the number of retained clauses.

| Destination | Objective on the ordinary branch |
|---|---|
| SAT or 3SAT | m clauses and the sum of d occurrences |
| Circuit SAT | One shared NOT per negative variable, one OR per d ≥ 2 and a final AND for m ≥ 2. A gate of arity k costs k wires. |
| QUBO | n original bits plus the sum of max(0, d − 2) private bits |
| Clique partition | n + 3 vertices plus one vertex per negative variable and four per binary OR update, with max(0, d − 1) updates per clause |

The empty clause forces the circuit and partition contradiction branches.
An empty conjunction uses a matching with 2n vertices in the partition
variant under comparison. The proof covers these branches. It does not
minimize over other gate bases, joint clause gadgets or arbitrary equivalent
formulas.

## Oriented linear bounds

[AtlasLinear](AtlasLinear.lean) uses the same insertion algorithm on signed
binary ILP and pseudo-Boolean matrices. A bound can justify another only
when the coefficient vector and relation are identical. Smaller upper
bounds and larger lower bounds are stronger. Equalities only justify exact
duplicates. Rows with opposite signs, scaled coefficients or different
relations remain separate.

In this order, mutual justification forces equality of the whole record.
The result therefore minimizes every nonnegative additive price on records,
including row count and number of nonzero entries. The compiler retains
the original coefficient width and packs the surviving right sides. The
identity on the original Boolean vector is a witness bijection in either
model. No row may be inferred by adding several inequalities.

## Conflict graphs and the Steiner shortcut

[AtlasConflict](AtlasConflict.lean) treats any simple graph on the Boolean
variables. Its accepted words are the independent sets with no cardinality
constraint. For each of the m edges ij, emit the clause ¬xᵢ ∨ ¬xⱼ.
Over all equivalent CNFs on exactly these variables, even allowing long
clauses, the minimum is m clauses and 2m literal positions. Both minima
are attained together.

To see why, set exactly i and j to true. Some competing clause must reject
this word. Each of the two singleton words satisfies the clause, so it
must contain both negative literals. Such a clause cannot reject the
two-bit word for a different edge. The lemma `charge` sums these distinct
obligations and works with other nonnegative costs. This proof assumes
neither single-clause justification nor an ordering on the competitor's
clauses. Introducing auxiliary variables changes the comparison class.

In the [Steiner star shortcut](../terminal.py), the sole terminal is the
center. Every selected subset of incident edges is a tree under the
repository convention, including the empty choice. If all edges fit the
budget, the conflict graph is empty. If every edge costs the whole positive
budget, the graph is complete. For n edges the latter case needs exactly
n(n−1)/2 clauses and n(n−1) literal occurrences. Lean checks the Boolean
result including the empty and singleton universes. The connection to the
Python star recognizer is tested separately.

## Reproduction and limits

Run `python -X utf8 -B -m np.research.atlas.basis.verify` from the repository
root with the checked Lean library installed. The [audit](../../../results/atlas-basis-lean.json)
binds the code, Lean declarations and [comparison index](../comparisons.csv).
It includes all 512 subsets of the nine distinct non-tautological clauses on
two variables, seven boundary cases, and the inputs actually reaching the
simplifier on the 220 indexed clause pairs. One Steiner star takes a separate
shortcut and is excluded. The 69 linear pairs contribute three inputs
apiece. A further 86 inputs exercise repeated and incompatible bounds,
signs, empty matrices, zero columns and mixed relations.

The [Python pass](../terminal.py) sorts by size before scanning and can use
a subset lookup for short clauses. The Lean program allows arbitrary input
order and removes previously retained supersets when needed. The replay
compares multisets of clauses up to literal order, all six costs and every
assignment through eight variables. The linear replay checks row multisets,
row counts, nonzeros, signed right-side widths and Boolean assignments
through eight variables. It keeps multiplicities in both clause
and literal comparisons. This is bounded evidence about the implementations.
A universal refinement proof of the Python fast path remains open.

The conflict replay compares every simple graph through five vertices
and the empty and complete graphs on six through eight vertices. This
gives 1,106 graphs and 34,763 assignments. It also checks the actual
Steiner shortcut on the atlas example and 16 star cases, for another
1,024 assignments. The Python boundary tests include no edges and the
256 and 257 edge cases on either side of the pairwise compiler limit.
