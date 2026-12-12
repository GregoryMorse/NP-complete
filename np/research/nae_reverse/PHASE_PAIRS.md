# Shorter positive NAE pairs through the existing phase

The registered B06 compiler enforces an opposite pair with the two
triples $(a,b,F_2)$ and $(a,b,T_1)$. Here $F_2$ has the first
retained variable's color and $T_1$ has the opposite color. When one
port already has the color of a distinct reference, keep just the
triple using that reference. A positive NAE triple with two equal
colors forces the third color to differ. The other triple was already
satisfied on every word allowed by the phase and the kept triple.

The research variant uses this rule on the first variable's own
complement binding, with $F_2$ as the reference. After the complement
bindings, there are two usable aliases for a binary-support row.
The first variable uses $F_2$, and its complement wire, when present,
uses $T_1$. The compiler preserves the order of all other triples
and reuses the ordinary B06 witness maps. No circular use of a
complement's own equality is needed to bind that complement.

On the live phase branch, the exact number of rows saved is

$$
\mathbf{1}_{\text{label 1 occurs negatively after cleaning}}
 + \#\{\text{cleaned binary rows that mention label 1 with either sign}\}.
$$

There are no savings on the contradiction and copy branches. The
declared label count stays the same and each saved row removes three
literal occurrences. For the input with two variables and the one
signed row $(-1,2,2)$, the output has seven variables and eleven
triples, down from thirteen triples. The two raw witnesses have one
normalized representative. The phase block itself is shared across
the whole output.

Lean proves equivalence on every target word, preservation of
well-formedness, the full witness bijection and the exact sum of
savings in emitted slots. The Python replay checks the source-level
formula above and both witness inverses against the complete small
target model sets. The audited candidate is callable separately
from the registered B06 constructor.
[Lean and Python audit](../../results/nae-positive-phase-pairs-lean.json).
