# Row transport on two exceptional positions and product-refinement costs

This analysis addresses two parts of the inherited-decomposition algorithm. The first is the transitive row terminal, including every label constraint in its output coset. The second is the cost of the product-refinement operation in an inherited phase. [Inherited Decompositions, Sections 6.3, 7.2 and A.6.4](https://arxiv.org/html/2611.01399v2)

## The row terminal with at most two exceptions per row

**Theorem.** In the supplied clean row normal form of Theorem A.23, suppose every source and target row is constant outside at most two positions. If there are $m$ rows of size $b$, the full row transporter can be found with polynomial additional work and polynomially many ordinary string-isomorphism calls on at most $b$ positions. This holds for arbitrary transitive local variation $N$ and arbitrary common quotient $H/N$. The subroutine also works with a symmetric top action by processing its two alternating cosets.

### Match the types on the orbitals

Use the color histogram of a row as its profile. Choose a background color of maximum multiplicity, breaking ties by the fixed input color order. The profile determines whether there are zero, one or two exceptional positions. Zero or one exceptional position gives a single $N$-type per profile by transitivity. For two exceptional positions of distinct colors, order them by color. For two with equal colors, use an unordered pair. Thus the $N$-types for this profile are exactly the $N$-orbits on ordered or unordered pairs of distinct positions. There are at most $b-1$ such orbits. For ordered pairs this follows by moving the first coordinate to a fixed point, and the unordered pair orbits are images of the ordered ones. These conclusions also handle tied background counts because the choice of background is unchanged by a row permutation on its positions.

Compute the orbitals on the at most $b(b-1)$ ordered pairs using the generators of $N$. Normality of $N$ makes each generator of $H$ induce a permutation on these orbitals. Use the resulting explicit action, or its unordered quotient, for the appropriate profile. Assign the source and target multiplicity of each type as a color, including zero on unoccupied types. One string transporter on these positions imposes the full multiset condition for this profile. Carry the exact preimage coset in $H$ forward, using its current generators and aligning the target by its representative at each call. There are at most $2m$ relevant profiles. This yields the common type-multiset transporter as a single coset, regardless of the order or solvability of $H/N$. The number of orbitals depends on transitivity of $N$, with no small-index condition on the stabilizer of the type multiset.

### Impose the sum and orientation on the surviving coset

Align the target by the type-transporter representative. Adopt the notation of Theorem A.23, with $A=N/N^*$ abelian and $B(x)=\sum_a B_a$, where $B_a$ is the image in $A$ of the local stabilizer of a representative of source type $a$. The label space is a torsor for $T=A/B(x)$. The group preserving the type multiset acts on it affinely by (A.6.4)'s lift and correction formula. It preserves $B(x)$ because it permutes the occupied types, mapping each local stabilizer to the corresponding one up to $N$-conjugacy. A representative and generators for the aligned type coset are enough to compute this action on any explicitly listed points, using the degree-$b$ row tables of Theorem A.23.

Put $B_0=\operatorname{im}(N_u\to A)$ for any one row position $u$. This subgroup is independent of $u$ since the point stabilizers are conjugate in $N$ and $A$ is abelian. It is $H$-invariant because $H$ permutes the point stabilizers. Therefore $C=(B_0+B(x))/B(x)$ is invariant under the linear part on $T$. There are at most $b$ cosets of $C$ in $T$, since

$$[T:C]=[A:B_0+B(x)]\le [A:B_0]\le [N:N_u]=b.$$

Also $|C|\le b$. If an occupied type has two exceptions at $u,v$, its stabilizer contains $N_{u,v}$, so $\operatorname{im}(N_{u,v}\to A)\le B_0\cap B(x)$ and

$$|C|=[B_0:B_0\cap B(x)]\le [N_u:N_{u,v}]\le b.$$

If the occupied type has at most one exception, its stabilizer already contains a point stabilizer and $C$ is trivial. These index inequalities use images of subgroups under a quotient and do not require an invariant complement to $C$.

First find the affine transporter between the two labels modulo $C$ by a point transporter on the cosets of $C$. Enumerate these positions by traversing the abelian quotient using its generators. If successful, align again using the returned representative. The source subgroup now preserves the source label fiber, a translate of $C$. Enumerate that fiber and use a second point transporter to match the full labels. Both actions have degree at most $b$. Orbit traversal gives a representative or emptiness and Schreier generators give the source point stabilizer. This can operate directly on the acting generators in the cover, so both label tests take polynomial time without further string-isomorphism queries. This also covers a singleton torsor. If there is no row, there is no constraint. If any type repeats, either matching parity is possible with the same sum because two equal-type matches can be exchanged. Otherwise impose the required sign using the homomorphism on the now-aligned distinct types, at most an index-two restriction. The row corrections and generators for the kernel $\operatorname{Aut}_J(x)$ are then constructed by the abelian equations in Theorem A.23, giving the full physical transporter. The label argument uses only one occupied type whose stabilizer contains a two-point stabilizer and still works if the total size $|T|$ exceeds $b$.

**Phase consequence.** In a row phase with $b\le N^{1-\alpha}$ and $1-\alpha<\gamma$, every extra oracle call is below the fresh-computation threshold $N^\gamma$. The two-point binary linear-code row example is covered without any enumeration of a solvable-subgroup transversal. For general row strings, the $N$-type orbit can be much larger than $b$, and the bound on $|C|$ no longer follows from a two-point stabilizer. Even on this restricted class, a polynomial cost including the smaller oracle calls requires the bound on the overall recurrence. [Two-point row example](gi_occupied_blocks.md#a-row-terminal-with-no-polynomial-index-solvable-quotient) · [Row correction and lift](https://arxiv.org/html/2611.01399v2)

## Account for inherited product refinements

All logarithms in this section are base two. A product factor of degree $b=d^r$, $d=\binom a k\ge a$ for $1\le k<a$, splits into $r$ intervals of ratio $d$. Its outer index is at most $2^r r!$. A useful distinction is between the cost of this individual event and the product of those costs along inherited paths. [Maróti, Theorem 1.1](https://users.renyi.hu/~maroti/primitive.pdf) · [Inherited Decompositions, Sections 6.1 and 7.2](https://arxiv.org/html/2611.01399v2)

### The order cutoff gives a polynomial index per event

For a product-action primitive quotient $P$ that reaches the product-refinement branch after the small-order test, $|P|>2^{c_0(\log b)^2}$ for a fixed positive $c_0$. On the other hand $|P|\le(2a!)^r r!$. Consequently

$$c_0 r(\log a)^2 < a\log a + \log(2r).$$

For all sufficiently large $a$, the second term on the right is at most $\tfrac12 c_0 r(\log a)^2$, uniformly in $r\ge2$. Hence $r<2a/(c_0\log a)$. For bounded $a$, the same inequality bounds $r$ by a constant because $\log(2r)=o(r)$. Thus $\log(2^r r!)\le r\log(2r)=O(r\log a)=O(\log b)$. This absorbs the actual outer index for one such split into a fixed polynomial in its quotient degree.

### The cumulative product-only charge

For a tower of interval ratios $b_i$ put $z_i=\log b_i$ and $E=\sum_i z_i\log z_i$, with the zero summand interpreted as zero. Then $E\le(\log s)\log\log s$ for active degree $s\ge2$. Restricting ratios downwards or splitting and reordering them cannot increase $E$. For a split, this follows from $\sum_j z_j\log z_j\le (\sum_j z_j)\log(\sum_j z_j)$ for the new logarithmic ratios. The product split drops $E$ by $r\log d\log r\ge r\log r$. In particular its index is at most $2^{2\Delta E}$. Thus the total product of outer indices along any inherited path is at most $2^{2E_{\rm root}}$.

This gives a cost bound for phase portions whose only recursive operations are product refinements and proper disjoint orbit splits. The bookkeeping between those operations has a fixed polynomial toll per node and per quotient coset. For active degree $s$ use weight $s^D2^{3E}$. At a product split the summed weight of the disjoint child orbits within a branch is at most $s^D2^{3(E-\Delta E)}$. Summing branches leaves at most $2^{-\Delta E}\le 1/4$ of the weight. The unused weight pays the polynomial toll times the number of quotient cosets, since the branch count is at most $2^{2E}$ and $s$ is above the phase threshold. At a proper disjoint orbit split the power slack is at least $s^D-(s-1)^D-1$, which also pays a polynomial toll for sufficiently large fixed $D$. The resulting product-only bound is $s_{\rm root}^{O(\log\log s_{\rm root})}$, with polynomial factors in the original phase size. If every product exponent $r$ is bounded, use instead $F=\sum_{b_i>1}(\log b_i-1)$. It is at most $\log s$ and decreases by $r-1$ per product split. Replacing $2^{3E}$ by $2^{DF}$ for large enough fixed $D$ gives a polynomial bound for that class.

### The cutoff sharpens the cumulative charge

Write $u=\log d$ and $z=ru$. The cutoff implies $\log r\le K u$ for an absolute $K\ge1$. Define thresholds $M_0=1$, $M_{j+1}=2^{M_j}$ and the continuous nondecreasing function

$$L(v)=j+\frac{1-M_j/v}{1-M_j/M_{j+1}}\qquad(M_j\le v\le M_{j+1}).$$

It takes integer values at the thresholds and is $O(1+\log^* v)$. The potential $P=F+\sum_{b_i>1}z_iL(z_i)$ cannot increase under restrictions or splits, since $F$ has that property and $L$ is nondecreasing. At a product split the drop contributed by the latter sum is $z(L(z)-L(u))$. For $r\ge4$, choose $j$ with $M_j\le u<T=M_{j+1}$. There are three cases.

1. If $z\le T$, the drop in $L$ is at least $(M_j/u)(1-1/r)\ge (\log r)/(2u)$, since $\log r\le\log z\le M_j$.
2. If $T<z<2T$, then $T\ge2u$. The drop up to $T$ is at least $M_j/(2u)\ge (\log r)/(4u)$, since $\log z\le M_j+1\le2M_j$.
3. If $z\ge2T$, the drop across $[T,2T]$ is at least $1/2$, since $2T\le M_{j+2}$. The cutoff pays the desired charge, as $1/2\ge (\log r)/(2Ku)$.

Multiplication by $z$ shows a drop of $\Omega(r\log r)$. For $r=2,3$ the drop in $F$ pays the bounded index. Thus $\log(2^r r!)=O(\Delta P)$ in all cases. With weight $s^D2^{C P}$ for a sufficiently large absolute $C$, the same disjoint-orbit summation proves a product-only bound of $s_{\rm root}^{O(1+\log^*\log s_{\rm root})}$. Scaling $C$ also pays polynomial overhead in the quotient index itself. All constants are independent of the number of refinements.

### The separate inequalities still allow a superpolynomial path charge

Start with a sufficiently large integer $d_0$ and set $d_{j+1}=d_j^{r_j}$ with $r_j=\lfloor\sqrt{d_j}\rfloor$. Split every ratio $d_{j+1}$ into $r_j$ ratios $d_j$, starting at $d_h$ and continuing to $d_0$. For a factor of degree $d_j^{r_j}$ the full natural product action of $S_{d_j}\wr S_{r_j}$ satisfies the primitive order test for the nonenumeration branch when $d_0$ is large. Indeed $\log |P|\ge r_j\log(d_j!)=\Omega(r_j d_j\log d_j)$, while $(\log b)^2=r_j^2(\log d_j)^2$. The group is primitive because the natural action is primitive and nonregular. Its coordinate index above the independent alternating factors is $2^{r_j}r_j!$. At each level, $\log(r_j!)=\Omega(r_j\log d_j)$, and the sum of the logarithms of the ratios on that level is $\log d_h$. Charging every such index along the full sequence thus costs $\Omega(h\log d_h)$ in the exponent. The level count $h$ is unbounded, even though each event has a polynomial index.

Writing $z_j=\log d_j$, we have $z_{j+1}\le2^{2z_j}$, so $\log^*z_h\le\log^*z_0+2h$. The hierarchical charge thus matches the iterated-log upper bound up to constants among sequences allowed by these inequalities. No reachability of the hierarchy by the actual dispatcher on a graph input has been shown. The inequalities alone cannot make the accumulated index polynomial. A new invariant on reachable refinements or a replacement for their explicit coset branching is needed. The affine primitive-quotient enumeration, visible local certificates and same-domain cap contractions have separate charges. The general phase budget and the transitive row terminal with arbitrary row strings remain open in this analysis. [Independent phase charges](gi_polynomial_bound.md#the-outer-enumeration-term-is-independent) · [Existing polynomial cases](gi_support_components.md)

## A polynomial bound for mixed quotient phases with small coordinate groups

Bound the actual coordinate permutation group $P_\mathrm{coord}$ at each product split of arity $r$ by $|P_\mathrm{coord}|\le A^{r-1}$ for one constant $A\ge 1$. Arity can grow with the input. This condition includes every solvable coordinate group by Dixon's bound $24^{(r-1)/3}$. The socle index of the product action is at most $2^r|P_\mathrm{coord}|$, since the kernel of the coordinate action has index at most $2^r$ over the independent alternating factors. [Dixon, Theorem 3](https://doi.org/10.1017/S1446788700004353) · [Inherited Decompositions, Lemma 8.2](https://arxiv.org/html/2611.01399v2)

Use the potential $F=\sum_{b_i>1}(\log_2 b_i-1)$ from the product argument. The replacement of one ratio $d^r$ by $r$ ratios of $d\ge 2$ drops $F$ by $r-1$, and the outer index $I$ satisfies

$$\log_2 I\le (2+\log_2 A)(r-1).$$

For $C\ge 3+\log_2 A$, give an active domain of size $s$ weight $s^D2^{CF}$. The disjoint child orbits in each quotient case have total size at most $s$. Thus the sum of child weights over all product cases is at most

$$I s^D2^{C(F-r+1)}\le\tfrac12s^D2^{CF}.$$

This same weight pays ordinary primitive quotient enumeration when its quotient of degree $b$ has order at most $b^e$ for a fixed $e$. In each branch, the child orbits have degree at most $s/b$ and total degree at most $s$. Restrictions do not raise $F$. The weighted child sum is thus at most $b^{e+1-D}s^D2^{CF}\le\tfrac12s^D2^{CF}$ for $D\ge e+2$. It also pays the affine quotient step on independent blocks when the spectral test applies. At most $c_0 b^2$ comparisons on $s/b$ points yield child weight at most $c_0 b^{2-D}$ times the parent weight, provided the block queries inherit the restricted tower or are fresh leaves below the cutoff. Choose $D$ so this factor is at most one half for $b\ge 2$. [Affine block transport](gi_row_affine.md#apply-the-affine-step-inside-an-inherited-quotient)

At a proper disjoint orbit split the power slack is at least $s^D-(s-1)^D-1$, which grows as $\Omega(s^{D-1})$. At an enumerated or product node the half-weight slack absorbs polynomial group operations in $s$ and in $I$. The product index is at most $s^C$, and the ordinary quotient index is at most $s^e$. Factors polynomial in the fixed phase size and the degree of the cover can be multiplied into the initial weight. Row terminals with polynomial extra work and polynomially many fresh calls bounded by the phase cutoff are terminal nodes with polynomial toll. These estimates give one polynomial bound for arbitrary mixtures of the listed operations, on both local work and the number of fresh calls. They require a separate bound for unrestricted coordinate groups, primitive quotients beyond the stated cases, and inherited certificates and cap continuations.

## Finite replay

The replay checks every common quotient map on small row instances against direct enumeration of even row matchings and their possible local correction labels. It also checks the product-refinement potential inequalities across several threshold boundaries. The square action exercises both levels of the sum label, while the eight-point row action exercises the common quotient $\operatorname{GL}(3,2)$. [Replay script](check_gi_row_phase.py)
