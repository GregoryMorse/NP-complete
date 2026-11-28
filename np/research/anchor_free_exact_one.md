# Signed terminal forcing and downstream sign costs

Research date: 2026-10-28. This is an unadmitted whole-transform candidate and a cost-model finding. The registered constructor and its formulas remain unchanged. Promotion must preserve the useful positive-target scenario and add complete parameter/count evidence.

## Anchor-free signed construction

The current SAT-to-signed-exact-one constructor uses a false/true anchor pair, R(F,F,T), then forces each final literal a with R(a,F,F). In the signed relation the alternative terminal R(a,-a,-a) is true exactly when a is true. It therefore needs no anchor variables. Each binary OR already has its unique three-helper extension without constants.

For a CNF with n declared variables, m nonempty clauses and G=sum(max(width-1,0)), emit the existing exact-one OR chains, then R(last,-last,-last) for each clause. Helpers follow the existing functional encoder. Projecting back to the n source variables is a bijection: every OR output/helper is fixed, and terminal triples impose exactly the original clauses. Repetitions, signed literals and unused declared inputs remain explicit. The empty conjunction retains n variables and no constraints; an empty clause maps to the existing one-variable false triple.

For the non-false branch, exact output counts are

```
N = n+4G; M = m+3G; L = 3m+9G.
```

The registered nonempty construction has N=n+2+4G and M=1+m+3G, so this saves two variables, one constraint and three occurrences in the signed target. This is a mathematical construction/correctness argument; it is not yet another registered implementation.

## Why the old form can still be useful

Let S_minus be source variables used negatively, and S_unit_plus the variables in positive unit clauses. The old distinct-negative-variable count is G+|S_minus|. The candidate count is G+|S_minus union S_unit_plus|. If L_minus is the number of source negative literal occurrences and t counts nonunit clauses plus positive unit occurrences, the candidate has L_minus+2G+2t negative occurrences, compared with L_minus+2G in the old construction.

The existing signed-to-positive conversion is identity when r=0. Otherwise it adds r complement variables plus a false/true pair and r+1 constraints. Consequently smaller signed N,M,L need not mean a smaller positive image.

For source clauses (x1),(x2),(x3), both constructions count one witness. The registered target has (N,M)=(5,4), is already positive, and stays (5,4). Signed terminal forcing gives (3,3), but its positive conversion gives (8,7). These four native targets are exhaustively counted in test_optimality_families.py. The retained construction must be chosen under the actual downstream objective, with negative-variable statistics included.

## Signed XOR phases

The exact-one XOR gadget

```
R(-a,u,v), R(-b,u,w), R(-z,v,w)
```

has three negatively used ports. Complementing a and b preserves z=a XOR b and gives

```
R(a,u,v), R(b,u,w), R(-z,v,w).
```

Both have six variables, three constraints, nine occurrences, and four total witnesses. The second has only one negatively used variable. Under the current positive conversion its image has nine variables and five constraints, compared with eleven and seven. The portfolio now uses this spelling. This is a checked symmetry transport, not a new synthesis/minimum claim for positive-only gadgets.

Similarly, complementing every literal of one NAE triple preserves that triple exactly. The OR row NAE(a,b,-z) can be written NAE(-a,-b,z). With the two implication rows already containing -a and -b, this reduces the standalone gadget's negatively used variables from three to two, while increasing negative occurrences from three to four for positive ports. Such syntax choices can change a later positive encoding even when the signed witness set is identical. Sign-aware objectives and their Pareto tradeoffs must be named separately from the N,M,L optimum.
