# Positional SAT to Subset Sum

The registered `K25-sum-sat` and `K25-sum-3sat` use the same positional
construction. The source is a CNF with declared variable count $n$, $m$
indexed clauses and maximum raw clause length $k$. An empty clause list gives
maximum zero. Repeated occurrences are counted individually.

Let $q$ be the least nonnegative integer with $k \le 2^q$, $C=2^q$,
and $B=\max(3,k+C)$. For each variable $i=0,\ldots,n-1$ and Boolean
value $s$ emit

$$
 A_{i,s}=B^{m+i}+\sum_{j=0}^{m-1}\operatorname{occ}_{j}(i,s)B^j.
$$

For each clause $j$ and each $b=0,\ldots,q-1$, emit $2^b B^j$.
The items are ordered by variable then value (false first), followed by
clause then slack bit. The target is
$T=\sum_i B^{m+i}+C\sum_j B^j$.
The destination vector has $N=2n+mq$, $b_A=\mathrm{width}(\max A)$,
$b_T=\mathrm{width}(T)$, and payload $Nb_A+b_T$. Here width is the
positive unsigned field width and the empty maximum is zero. Both fields
are bounded by $\max(1,(q+2)(n+m))$. Since $q\le k$, the corresponding
payload bound is polynomial in the declared source parameters.

For every subset, a variable digit is at most two and a clause digit is at
most $k+C-1$. Both fit in base $B$. Matching the target forces exactly
one item for each variable. A clause with $s_j$ satisfied occurrences
needs slack $C-s_j$, which fits exactly when $s_j>0$.
The binary slack is unique. Decode by reading the true item for each
variable. Both directions account for declared unused variables and include
empty formulas, empty clauses, repeat literals and tautologies.

The `SatSubsetSum` and `SatSubsetCosts` modules prove the ordinary witness
bijection, equality of counts, packed item indices and size formulas. The
shared unsigned radix lemmas linearize selections and recover digits by
division and remainder. The slack lower bound applies when the scheme must
cover all deficits at the maximum clause width. Smaller instance-specific
ranges and different encodings remain separate questions.

The canonical verifier compares 492 profiles with the registered Python
constructor. It checks all source and target worlds for 483 profiles and all
source worlds for another seven. Two large declared instances check only
emitted data and fields. The checks cover 34,299 target worlds, 1,955 source
worlds and all eight distinct three-literal clauses on three variables.
[Lean source](formal/NPFormal/Numeric/SatSubsetSum.lean) ·
[Size proofs](formal/NPFormal/Numeric/SatSubsetCosts.lean) ·
[Verification](formal/verification.json)
