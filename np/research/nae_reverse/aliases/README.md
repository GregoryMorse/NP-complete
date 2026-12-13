# Signed to positive NAE with one wire per required polarity

For the single constraint $NAE(¬x,y,z)$, store the opposite of the
value of $x$ and remove the negation. If $x$ is the pinned variable,
complement the entire stored word too. Both operations preserve the
NAE constraint when applied with the corresponding sign changes.
The [new compiler](routes.py) emits **three labels and one triple**.
The [earlier compact construction](../phase_pairs.py) used eight
labels and eleven triples. Both give six raw witnesses and three
pinned witnesses.

## Construction and sizes

Start with $n$ declared labels. Remove each row containing both signs
of a variable. Count $c$ remaining indexed rows, including duplicates.
A row using just one label makes the input impossible. Otherwise define

- $b$ as the number of two-label rows and $u$ as the number of those
  that omit label 1.
- $M$ as the labels appearing with both signs in the remaining rows.
- $r$ as the number of members of $M$ other than label 1.

Store each negative-only variable inverted. Complement every stored
bit if label 1 is inverted. More precisely, for inversion flags $d_i$,
store $y_i=x_i⊕d_i⊕d_1$. This map is its own inverse and $y_1=x_1$.
For zero labels use the empty word. Every occurrence now uses a
positive port except the negative occurrences of mixed labels.

| Case | Labels | Triples |
|---|---:|---:|
| Impossible one-label row | 5 | 10 |
| No mixed label and no binary | $n$ | $c$ |
| Otherwise | $n+r+4$ | $9+2r+c+u$ |

For $N$ labels and $T$ triples there are $3T$ occurrences, $N$
ordinary witness bits, variable identifier width
$\max(1,\operatorname{bitlength}(N))$ and maximum width three
(zero on the empty tape). In the live phase case use the
[existing nine-row header](../POSITIVE_ANCHOR.md) with signals
$(y_1,F_2,T_1,T_2,T_3)$, where $F_2=y_1$ and each $T_i=¬y_1$.
Use $T_1$ itself for $¬y_1$. Give each other mixed label its own
complement. Two triples per pair, one with each reference color,
force the two ports to differ.

Emit one positive triple for a row of width three. For a binary
with a phase endpoint, the third slot duplicates that endpoint's
color via $F_2$ or $T_2$. For any other binary, emit both triples.
All three vertices of every edge are distinct. Decoding discards
the added labels and reverses the orientation. Encoding determines
all extra labels. The Python compiler uses sparse sets and sorts the
used negative labels. With $m$ input triples the expected construction
cost is $O(m\log(m+2))$ word operations and $O(m+1)$ space. Materializing
a witness also visits all $n$ labels. Lean proves semantic and dimension
statements, independent of that runtime estimate.

## Exactly what is optimal

Fix the preprocessing, orientation, retained wires and separate indexed
tests above. The impossible branch uses a fixed complete five-vertex
hypergraph. Its size is a convention. For an active header allow
subsets and repetitions of the nine canonical edges requiring the
same five-label phase relation. Require the complement bank to work
before clause tests are applied. The bank may include extra helpers,
use arbitrary simple positive triples and mix different pairs.

1. The [header proof](../PositiveNaeAnchor.lean) requires all nine
   canonical rows. One distinct physical label is reserved for each
   prescribed signal, including declared unused variables.
2. **Every such complement bank requires at least $2r$ rows.** Take
   one legal assignment. Flipping any one of the $2r$ data ports,
   leaving everything else unchanged, must falsify a bank row.
   Each satisfied simple NAE triple can detect at most one flip,
   that of its minority vertex. This is the critical-edge observation
   used in [hypergraph coloring](https://arxiv.org/pdf/1107.2341#page=12).
   The [formal argument](AliasMinimum.lean) charges each port to
   a different row. It needs no disjointness between bank gadgets.
3. Each indexed test must reject some input, so it needs at least one
   row. For an ordinary binary, test both equal inputs 00 and 11,
   and one legal unequal input. Allow each polarity of each endpoint
   on at most one physical wire. Other signals, including any private
   bits, can be held fixed at the legal assignment while testing the
   forbidden words. A single row rejecting both must be monochromatic
   on each. If its color changes, it needs three moving wires of the
   same initial color, but there are at most two. If the color stays
   fixed, all three wires stay fixed on the legal assignment too.
   These are the precise conditions in `Endpoints` and `Test`.
4. [Adding these bounds](AliasCosts.lean) gives simultaneous minima
   in labels, triples and occurrences. On any positive instance two
   different target witnesses for the same source agree on all
   prescribed signals. [Strict division](AliasTags.lean) thus needs
   at least one further bit if the input has no incoming tag.
   A single free bit suffices. It is an audit control and is dominated
   by the direct bijection for ordinary count recovery.

The theorem leaves open other phase gadgets, flipping selected rows,
merging the bank with the tests, sharing tests across clauses, changing
the retained interface or redesigning the incoming reduction.

## Endpoints and checks

The direct raw signed-to-positive map preserves counts exactly, as
does pinned-to-pinned. For the other 48 selected inputs, fix the
[conversion to signed NAE](../fibers/README.md) separately for each
contract. The positive suffix is bijective in each case.

| One clause $x∨y∨z$ | Labels | Triples | Accepted words |
|---|---:|---:|---:|
| Raw decision | 10 | 13 | 18 |
| Pinned exact | 12 | 19 | 7 |
| Raw uniform with divisor two | 12 | 19 | 14 |

Only the two raw contracts contribute to these 48 atlas cells.
The variable multiplicities of decision witnesses rule out a fixed
integer divisor in this example. [AliasPaths](AliasPaths.lean)
composes the calculations with any exact SAT prefix.

Run `python -m np.research.nae_reverse.aliases.verify` from the
repository root. The [audit](../../../results/nae-aliases-lean.json)
checks 46 declarations, 1,437 layouts and 6,465 round trips on 479
profiles, plus 294 complete boundary inventories. The Python tests
also check every ordered pair of signed triples on two labels and
all subsets of the eight sign patterns on three distinct labels.
Against the previous compact compiler the 479 profiles save 613 labels
and 985 rows in total. Exactly 343 use fewer labels. This finite
comparison does not estimate a speedup or a workload distribution.
