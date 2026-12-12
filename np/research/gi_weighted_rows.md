# Exact row compression by type and total shift

The transitive row terminal can replace its residual quotient enumeration
with one string-isomorphism query on at most $2Tb$ positions when the source and
target each have $T$ distinct within-row types on $b$ positions. The query
retains the common quotient constraint, the abelian sum, and row parity.
The output lifts to the full physical transporter. In the inherited phase
this is useful when $2Tb$ is below the fresh-query cutoff. The construction
uses the local tables and clean normal form of Theorem A.23.
[Inherited Decompositions, Appendix A.6.4](https://arxiv.org/html/2611.01399v2#A6.SS4).

## The weighted cover

Use the paper's right-action notation. There are $m>0$ physical rows.
The within-row kernel is $K\le H^m$. Its projection to $H/N$ is diagonal
and surjective, and its intersection with $N^m$ consists exactly of the
tuples whose images sum to zero in $A=N/N^*$. Independent row
permutations act by $\operatorname{Alt}(m)$. For $h\in H$ set

$$
e(h)=\sum_{i=1}^{m}\overline{h^{-1}k_i}\quad
\text{for a lift } (k_1,\ldots,k_m)\in K \text{ of } hN .
$$

A different lift changes the sum by zero, because their quotient lies
in the zero-sum kernel. Conjugation by $H$ acts on $A$, and writing this
action on the right gives

$$e(hh')=e(h)^{h'}+e(h'),\qquad e(hn)=e(h)-m\bar n\quad(n\in N).$$

For any nonnegative integer weights $d_1,\ldots,d_\ell$ summing to
$m$ with at least one weight coprime to $|A|$, form the group of common-quotient
tuples $(k'_1,\ldots,k'_\ell)$ in $H^\ell$ satisfying

$$\sum_{j=1}^\ell d_j\overline{h^{-1}k'_j}=e(h),\qquad k'_jN=hN.$$

The displayed identities prove independence of $h$ and closure under
composition. The group has explicit generators on $\ell b$ points.
Distinguish a weight $d_{j_0}$ coprime to $|A|$, with inverse $v$ modulo
$|A|$. For every other coordinate $j$ and generator $n$ of $N$, put
$n$ there and $n^{-v d_j}$ at $j_0$.
Include a copy of $N^*$ at $j_0$. These generate the weighted zero-sum
kernel, since every choice of the other coordinates extends to a tuple
and the remaining difference is in $N^*$ at the distinguished entry.
For each supplied generator of $K$, write its coordinates as $h n_i$.
Put $h$ in every compressed coordinate except $j_0$, where the map is
$h(n_1\cdots n_m)^v$. This lift has the required weighted sum and the
same image in $H/N$. Together the kernel and lifted generators give
the whole weighted group. The construction uses permutation products,
powers and the supplied quotient maps and has polynomial cost even
when the order of $A$ is large.

## Two coordinates per type suffice

For a source type $a$ of multiplicity $w_a$, write its physical rows
as $z_a^{u_i}$ with $u_i\in N$. Use two compressed coordinates, with
weights $w_a-1$ and $1$. Their strings are $z_a$ and $z_a^{U_a}$,
where $U_a$ is the product of the $u_i$. Construct the target coordinates
the same way. The weighted group is used on these $2T$ coordinates,
along with independent permutations of equal-weight **pairs**. Both
copies in a pair always move together. Sort source and target pairs
by their multiplicities to align the coordinate weights, rejecting
unequal weight inventories. When all types have multiplicity one, keep
the original order of the types in both strings and use
$\operatorname{Alt}(T)$ on the pairs. For $m=0$ the row constraint is
vacuous. A specified input right coset is handled by aligning the
target with its representative first.

Here is the exact comparison for one candidate $hN$ and one matching
of types, sending $a$ to $c$ of multiplicity $w$. Choose $\tau\in N$
with $z_a^{h\tau}=z_c$. Write the matched target rows as $z_c^{v_j}$,
and write $B_c$ for the image in $A$ of the $N$-stabilizer of $z_c$.
The set of possible sums of the physical corrections for this type is

$$w\bar\tau+\sum_j\bar v_j-\sum_i\overline{h^{-1}u_i h}+B_c.$$

Each individual correction has the corresponding offset and the
subgroup $B_c$. The sum contains exactly one copy of this subgroup
because $w\ge1$. The first compressed coordinate contributes
$(w-1)\bar\tau+(w-1)B_c$. The unit-weight coordinate contributes
$\bar\tau+\overline{V_c}-\overline{h^{-1}U_a h}+B_c$.
Their sum is the physical coset, using $(w-1)B_c+B_c=B_c$.
The unit-weight copy preserves the full subgroup even when the
multiplicity is divisible by the exponent of $B_c$. When $w=1$
the other coordinate has weight zero and only checks type compatibility.
These equalities hold in every type match, so the compressed tuple can
have weighted sum $e(h)$ exactly when the original tuple can have
unweighted correction sum $e(h)$. In both cases the corresponding
tuple belongs to the kernel cover.

If $\gcd(w,|A|)=1$, use one coordinate of weight $w$ instead. Replace
$U_a$ and $V_c$ by their powers with exponent $w^{-1}\bmod |A|$.
The same calculation gives the physical coset, now using $wB_c=B_c$.
The single-copy choice depends only on the multiplicity, so permitted
type permutations preserve the one- or two-copy layout. Either a
two-copy type provides a unit entry or every weight is coprime to
$|A|$. Thus the weighted cover can always be generated as above.
The exact carrier uses
$b\bigl(T+\#\{a:\gcd(w_a,|A|)>1\}\bigr)$ positions. In particular
all multiplicity-one types use one copy. When $|A|=1$ the weighted
condition is vacuous and every type uses one copy.

If any type repeats, a swap of two same-type matches changes parity
without changing any of the cosets of total corrections. Every feasible
type match therefore admits an even physical row permutation. If all
types are distinct, the permitted pair permutations impose exactly the
original parity. This proves equality of the projected solution sets
in $H/N$. A symmetric top action is processed in its two alternating
cosets by aligning the target separately in each and merging the
physical answers.

Apply exact string isomorphism to the compressed instances under
the weighted group and its pair permutations. Project the representative
and source stabilizer generators to $H/N$. Use any physical lift of each
and solve the original row correction equations from the local tables.
Add the generators of the full kernel stabilizer $\operatorname{Aut}_J(x)$.
The reconstructed automorphism group contains the kernel and projects
onto the exact image of the source stabilizer. The corrected representative
then gives the complete physical transporter.
[Local corrections and kernel construction, Theorem A.23](https://arxiv.org/html/2611.01399v2#A6.SS4).

## Phase cost on compressible terminals

Let $N_{\rm phase}$ be the size of the phase root, with the original
row threshold $b\le N_{\rm phase}^{1-\alpha}$ and fresh cutoff
$N_{\rm phase}^\gamma$. For any fixed $\delta<1$, the promise
$T\le m^\delta$ gives

$$2Tb \le 2N_{\rm phase}^{1-\alpha(1-\delta)}.$$

Here $mb\le N_{\rm phase}$, and the bound follows from
$m^\delta b=(mb)^\delta b^{1-\delta}$. Choose
$\gamma>\max(2\alpha,1-\alpha(1-\delta))$ and absorb the factor of
two in the finite cutoff. The row node then contributes polynomial
bookkeeping, its polynomially many original $b$-point table queries,
and one fresh query below the same cutoff. For example, when all
occupied type multiplicities are distinct,
$m\ge T(T+1)/2$ supplies $\delta=1/2$ with a constant factor. The
bound also applies with arbitrary multiplicity ties whenever the
type inventory is small enough.

When every type is distinct the carrier still has $mb$ positions.
Even in the compressible class, inherited product refinements,
primitive quotient tests, and certificate and cap steps elsewhere in the
phase need their own joint polynomial budget. This is a replacement
for one terminal charge under a checkable size condition.
[Phase recurrence and other charges](https://arxiv.org/html/2611.01399v2#S7).

The finite replay compares the attainable correction sums of the
compressed and original supports over 5,536 common-action cases,
including all 168 elements of a nonsolvable linear quotient in
each eight-point case. It compares all 43,648 possible correction
budgets, verifies a 128-element generated weighted cover with a
nonzero lift offset, and exhibits a repeated type where one weighted
copy loses a permitted correction. The replay uses complete
enumeration for the small instances.
[Replay script](check_gi_weighted_rows.py).
