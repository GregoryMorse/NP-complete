"""Kernel-checkable lookup tables for paired SAT coverage on zero to three variables.

Each table has one row system per truth table, in lexicographic assignment
order. Candidate generation is untrusted. Lean validates the entire finite
family against arbitrary competing systems on the same labelled slots.
"""

from functools import lru_cache
from itertools import product
from types import MappingProxyType


def labels(n):
    return (*range(-1, -n-1, -1), *range(1, n+1))


def mask(n, row):
    return sum(1 << (abs(x)-1+n*(x > 0)) for x in row)


def decode(n, support):
    return tuple(x for i, x in enumerate(labels(n)) if support >> i & 1)


def valuations(n):
    return product((False, True), repeat=n)


def choices(a):
    return sum(1 << (i+len(a)*b) for i, b in enumerate(a))


def antichains(rows, chosen=()):
    yield chosen
    for i, x in enumerate(rows):
        yield from antichains(tuple(y for y in rows[i+1:] if y & x not in (x, y)), (*chosen, x))


def cost(tests):
    return len(tests), sum(map(len, tests)), max(map(len, tests), default=0)


@lru_cache(maxsize=4)
def library(n):
    """Synthesize using simple clauses and nonredundant pairs as a search space."""
    if n not in range(4):
        raise ValueError('exhaustive library size must be in 0..3')
    guards = tuple(mask(n, (-i, i)) for i in range(1, n+1))
    rows = tuple(m for m in range(1 << (2*n)) if all(m & g != g for g in guards))
    words = tuple(choices(a) for a in valuations(n))
    out = {}
    for tape in antichains(rows):
        bits = tuple(all(w & m for m in tape) for w in words)
        tests = tape + tuple(g for g in guards if not any(m & g == m for m in tape))
        key = len(tests), sum(x.bit_count() for x in tests), max((x.bit_count() for x in tests), default=0)
        if bits not in out or key < out[bits][0]:
            out[bits] = key, tests
    return MappingProxyType({b: tuple(decode(n, m) for m in out[b][1]) for b in valuations(1 << n)})


def components(n, rows):
    """Variable components in index order, including isolated variables."""
    if n <= 3:
        yield tuple(range(1, n+1)), rows
        return
    parent = list(range(n+1))

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for row in rows:
        first = root(abs(row[0]))
        for x in row[1:]:
            parent[root(abs(x))] = first
    groups = {}
    for i in range(1, n+1):
        groups.setdefault(root(i), ([], []))[0].append(i)
    for row in rows:
        groups[root(abs(row[0]))][1].append(row)
    for indices, clauses in groups.values():
        yield tuple(indices), tuple(clauses)


def component_tests(n, rows, strict=False):
    """Optimize bounded components, unate components and implication cycles.

    The caller provides normalized rows. Reject unsupported inputs instead
    of assigning their output a minimum claim. Any known empty component
    suffices to decide the full product.
    """
    if () in rows:
        return ((),)
    result = []
    unsupported = False
    for indices, clauses in components(n, rows):
        k = len(indices)
        if k <= 3:
            at = {x: j for j, x in enumerate(indices)}
            bits = tuple(all(any(a[at[abs(x)]] == (x > 0) for x in row) for row in clauses)
                         for a in valuations(k))
            if not any(bits):
                return ((),)
            for test in library(k)[bits]:
                result.append(tuple(indices[abs(x)-1] * (1 if x > 0 else -1) for x in test))
            continue
        signs = {x for row in clauses for x in row}
        unate = all(-x not in signs for x in signs)
        if not unate:
            cycle = {frozenset((-x, indices[(j+1) % k])) for j, x in enumerate(indices)}
            if {frozenset(row) for row in clauses} != cycle:
                unsupported = True
                continue
        units = {abs(row[0]) for row in clauses if len(row) == 1}
        result.extend(clauses)
        result.extend((-i, i) for i in indices if i not in units)
    if unsupported:
        raise ValueError('component larger than three requires a unate tape or an implication cycle')
    if strict:
        result.append((-(n+1), n+1))
    return tuple(result)


def certificate(n, bits, tests):
    """Supply private failures and repairs, or an isolated assignment."""
    good = tuple(choices(a) for a, truth in zip(valuations(n), bits, strict=True) if truth)
    rows = tuple(mask(n, row) for row in tests)
    proofs = []
    for m in rows:
        for w in range(1 << (2*n)):
            if w & m or w.bit_count() > n or any(not w & s for s in rows if s != m):
                continue
            repairs = [v for v in good if (v & ~w).bit_count() == 1 and v & m]
            if all(any(v & (1 << i) for v in repairs) for i in range(2*n) if m >> i & 1):
                proofs.append((w, repairs))
                break
        else:
            assert n == 3 and cost(tests) == (6, 12, 2)
            assert all(any(not v >> i & 1 for v in good) for i in range(2*n))
            a = next(v for v in good if all((v ^ u).bit_count() != 2 for u in good))
            return 'isolated', a >> n
    return 'repaired', proofs


def lean_list(items):
    return '[' + ','.join(items) + ']'


def lean_bits(bits):
    return lean_list(str(b).lower() for b in bits)


def lean_tests(tests):
    return lean_list(lean_list('⟨%d,%s⟩' % (abs(x)-1, str(x > 0).lower()) for x in row)
                     for row in tests)


def leaves(n):
    for i, (bits, tests) in enumerate(library(n).items()):
        proof, data = certificate(n, bits, tests)
        arg = ('(fun i => Nat.testBit %d i.val)' % data if proof == 'isolated' else
               lean_list(f'({w},{lean_list(map(str, vs))})' for w, vs in data))
        yield (f'def t{n}_{i} : Tape {n} := {lean_tests(tests)}\n'
               f'theorem c{n}_{i} : Valid t{n}_{i} {lean_bits(bits)} := by\n'
               f'  apply {proof} _ _ {arg} <;> decide\n')

def selector(n):
    k = 1 << n
    names = [f'b{i}' for i in range(k)]
    bits = lean_list(names)

    def tree(depth, base):
        if depth == k:
            return f't{n}_{base}'
        a, b = tree(depth+1, 2*base), tree(depth+1, 2*base+1)
        return f'(if {names[depth]} then {b} else {a})'

    clauses = '\n'.join(f'  · exact c{n}_{j}' for j in range(1 << k))
    cases = ' <;> '.join('cases ' + name for name in names)
    peel = '\n'.join(f'  obtain ⟨{name},bs,rfl,h{i+1}⟩ := peel bs h{i}' for i, name in enumerate(names))
    return (f'def lookup{n} : List Bool → Tape {n}\n'
            f'  | {bits} => {tree(0,0)}\n'
            f'  | _ => []\n'
            f'set_option maxHeartbeats 2400000 in\n'
            f'theorem valid{n} (bs : List Bool) (h0 : bs.length={k}) : Valid (lookup{n} bs) bs := by\n'
            f'{peel}\n  obtain rfl := List.length_eq_zero_iff.mp h{k}\n'
            f'  {cases}\n{clauses}\n')


def generate():
    data = '\n'.join(''.join(leaves(n)) + selector(n) for n in range(4))
    return HEADER + data + FOOTER


HEADER = """
namespace NPFormal.PairedCover.Small
open ClauseFrontier Blocks

theorem peel (bs : List Bool) {k : Nat} (h : bs.length=k+1) :
    ∃ b t,bs=b::t ∧ t.length=k := by
  cases bs with
  | nil => contradiction
  | cons b t => exact ⟨b,t,rfl,Nat.succ.inj h⟩

"""

FOOTER = """
def lookup : (n : Nat) → List Bool → Tape n
  | 0 => lookup0
  | 1 => lookup1
  | 2 => lookup2
  | 3 => lookup3
  | _ => fun _ => []

theorem all_tables (n : Nat) (bs : List Bool) (h : n≤3) (len : bs.length=2^n) :
    Valid (lookup n bs) bs := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact valid0 _ len
  · exact valid1 _ len
  · exact valid2 _ len
  · exact valid3 _ len

theorem complete (p : CNF) (h : p.n≤3) : Certified p (lookup p.n (table p.clauses)) := by
  apply certified
  exact all_tables _ _ h (by rw [table,List.length_map,count])

def leaf (p : CNF) (h : p.n≤3) := finish _ (complete p h)

inductive Layout : CNF → Type where
  | small (p : CNF) (h : p.n≤3) : Layout p
  | ring (k : Nat) (h : 2≤k) : Layout (Cycle.ring k)
  | unate (p : CNF) (a : Fin p.n → Bool) (sat : p.Satisfied a)
      (all : ∀ r∈rows p,∀ l∈r,l.eval a=true) : Layout p
  | both {p q : CNF} (a : Layout p) (b : Layout q) : Layout (formula p q)

def compile : {p : CNF} → Layout p → Compiled p
  | _,.small p h => leaf p h
  | _,.ring k h => cycle k h
  | _,.unate p a sat all => monotone p a sat all
  | _,.both a b => append (compile a) (compile b)

theorem minimum {p : CNF} (plan : Layout p) :
    Optimal (compile plan).tests ∧ Optimal (strict (compile plan)).tests :=
  ⟨(compile plan).valid.optimum,(strict (compile plan)).valid.optimum⟩

end NPFormal.PairedCover.Small
"""
