# One-hidden-variable table frontiers

For a finite table relation, each live hidden label permits a product
of nonempty subsets of the retained domains. A label with an empty
factor accepts no word and can be removed. A product contributes one
hidden label and the sum of its subset cardinalities to the total
number of tuples across the binary tables. Decision equivalence is
set cover by these products, exact counting is a partition by them,
and a prescribed factor \(q\) is a cover with every accepted word
covered exactly \(q\) times. For Boolean domains the exact case is
disjoint sum-of-products. [Primary DSOP source](https://arxiv.org/abs/1204.5306).

An exact dynamic program branches on a remaining accepted word.
Every feasible completion contains a product covering that word.
The decision recurrence clears all its covered words. The counted
recurrence subtracts one from each covered residual and permits a
product only when no residual becomes negative. The zero state has
cost \((0,0)\), and each transition adds one label and its tuple
cost. At a fixed residual state, a dominated layout stays dominated
after any identical sequence of extensions. Induction on the sum
of residuals supplies the optimality argument in this explicit class.

The [four-port sweep](box_verification.json) covers all 65,536 Boolean relations. Decision and
exact minima differ on 1,796 relation tables. Each has a single
nondominated point under the two checked contracts and this cost
pair. This is a finite result for ordered, named ports, without
quotienting permutations or sign flips. For a strict uniform factor,
the search covers every relevant positive divisor. More labels than
the largest improving label budget cannot improve either coordinate,
since a live label costs at least four tuples. A volume lower bound
discharges 5,992 factor profiles and bounded search checks the
remaining 1,212. None improves either exact coordinate.

One example is the union of two two-dimensional faces with disjoint
free coordinates, meeting at the all-false word. Any product that
contained a nonzero word from each face would contain a word with
nonzero bits in both parts. The two faces themselves give the decision
minimum \((2,12)\). The two labels cover the all-false word twice
and other allowed words once. Exact counting needs three labels
because there is a unique label covering the common point and the
other face with that point removed needs at least two products.
With at least three labels the decision tuple cost is at least twelve
even before counting free coordinates. Three disjoint products covering seven words must have cardinalities
\(4,2,1\), so their tuple count is \(6+5+4=15\). Four labels already
cost at least sixteen tuples. The exact point is \((3,15)\).

## C07 optimization candidate

For a ternary table with two values per port, the complete catalogue
finds matching minimum label and tuple counts for exact counting.
The prototype substitutes those finite layouts and retains singleton
rows for the other arities and domain sizes. Private labels are unique
on each allowed source row. The complete Python check passes on 264
profiles, with 1,032 inverse pairs and 4,941 complete target worlds.
The target domain sum falls on 221 profiles.

For an ordinary distinct-input OR gate the accepted relation is
\(\{000,011,101,111\}\), in input/input/output order. The first three
rows require separate labels. They cannot share a product because the
other corners of the implied rectangle include a forbidden row.
Use the first two singletons and a third product with the second input
free, which covers \(101,111\). This attains three labels and ten
tuples, compared with four labels and twelve tuples for the registered
row-by-row encoding. Three labels need at least nine baseline entries
and one additional value to cover a fourth row. Four live labels
already need twelve entries.

For a single clause of width \(k\geq3\) on distinct declared ports,
the registered C06/C07 chain has \((3k-4,8k-12,3k-5,12k-21)\)
in variables, domain entries, constraints and tuples. Compressing the
distinct-input OR gates changes those entries to
\((3k-4,7k-10,3k-5,10k-17)\). The direct first-true star has
\((k+1,3k,k,k(3k-1)/2)\). It uses fewer tuples than the registered
chain for \(k=3,4,5\), ties at \(k=6\), and uses more from \(k=7\)
onward. Against the compressed chain the crossover is between
\(k=4\) and \(k=5\). The maximum domain cardinalities are \(k\),
four and three for the star, registered chain and compressed chain.
The structural formulas match Python for every tested arity from
three through 64. These are comparisons across the three layouts.

More generally let the faces have respective free widths \(a,b>0\).
For uniform factor \(q\), the \(q\) labels covering the all-false word
each belong to one face. Assign every label containing only that word
to either face. If \(t\) of these labels are assigned to the first
face, the first face's singleton words require at least \(a(q-t)\)
additional labels, since a product avoiding the common point cannot
contain two of those singleton words. The other face requires at
least \(bt\) additional labels. This gives at least
\(q(1+\min(a,b))\) labels. Keeping the larger face intact and using
first-true labels for the other face with the intersection removed
attains the bound for exact counting. Cloning those labels attains it
for factor \(q\).

## Stronger OR tuple argument

The OR entry bound holds for **all hidden domain sizes** in the same
star class. First charge \(qk^2\) baseline entries to the required
singleton witnesses. For every pair of true ports, charge one
additional entry per selected label:

- If the label accepts a singleton, its anchor is unique. Charge
  the true entry at the other port of the pair.
- If the label accepts no singleton, it cannot accept two distinct
  two-true words. A product also accepts their coordinatewise meet,
  which would have at most one true port. Charge the true entry at
  the first port of the pair.

The pair charges for each label are distinct. A charge to a label
with no anchor cannot use a baseline entry. A charge to an anchored
label uses a true entry at a port whose baseline value is false.
This gives \(q(k^2+\binom{k}{2})\) tuples without a label-count
hypothesis. For decision choose one label per singleton and pair,
allowing other labels anywhere. The first-true construction attains
this tuple bound and the independent label bound. Its factor-\(q\)
clone attains both for the prescribed count contract.

The canonical Lean audit covers the strengthened bound for one
hidden variable and its binary port tables.
[Lean theorem](../../formal/NPFormal/CSP/StarTupleGeneral.lean) ·
[Canonical audit](../../formal/verification.json).
