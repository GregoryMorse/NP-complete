# Direct Boolean tables for 3SAT

One explicit positive table per source clause retains every declared
variable. Each scope lists the distinct variables in first-occurrence
order. The allowed rows are exactly the assignments that satisfy the
clause. The ordinary witness maps convert Boolean values to and from
the integer domain labels \(0,1\). The strict reference adds a single
free Boolean variable, so the original count is the target count divided
by two. This reference is larger in declared variables and witness bits.

For clause \(i\), let \(a_i\) be its number of distinct variables and
\(t_i=1\) when it contains both signs of a variable, otherwise \(0\).
Its table has \(2^{a_i}-1+t_i\) allowed rows. The destination has \(n\)
variables, \(m\) tables, maximum arity \(\max_i a_i\) with default zero,
\(\sum_i a_i\) scope positions, and \(\sum_i a_i(2^{a_i}-1+t_i)\)
allowed tuple entries. An empty clause has an empty table on the empty
scope. The empty formula has no tables and preserves all declared bits.

For a single OR of three distinct positive ports, the direct table has
size \((3,1,3,7,21)\) and the registered C06 chain has size
\((4,2,3,7,18)\), in coordinates (variables, tables, maximum arity,
allowed tuples, allowed tuple entries). The direct layout saves a
variable and a table. The chain stores three fewer tuple entries.

Lean proves that a conjunction of Boolean tables of arity at most two
is closed under coordinatewise majority, including after projecting
away arbitrarily many Boolean helpers. Three singleton true inputs
show that OR3 fails this closure. Thus arity three is necessary for
decision, exact and positive-division representations that retain the
three ports by projection. With just the three retained variables, some
table must reject all-false. Its scope must contain every port, and its
allowed tuples must include the seven distinct satisfying assignments.
The direct table attains the joint minimum in that class. Wider domains,
alternative boundary codecs and the full tuple-entry frontier are open.

Run `python -m np.research.boolean_tables.verify`. It checks the Lean
axiom dependencies and exhausts the compiled targets for all 256
subsets of the eight signed three-variable clauses and all raw single
clauses of width zero through three on up to three declared variables.
The direct construction is a research reference for C06 and stays
outside the registered portfolio.
[Compiler](compiler.py) · [Lean proof](../../formal/NPFormal/CSP/BooleanTables.lean) · [Evidence](verification.json).
