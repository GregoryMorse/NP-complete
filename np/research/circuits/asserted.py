"""A signed root compiler. Unasserted intermediate wires remain functional."""

from np.circuits import CircuitCNF
from np.families.boolean import CircuitSAT
from np.reductions import Reduction


def _neg(x):
    return not x if type(x) is bool else -x


def _simplify(op, args):
    """Return a literal/constant or a gate over signed one-based node IDs."""
    if op in ('true', 'false'):
        return op == 'true'
    if op == 'not':
        return _neg(args[0])
    if op == 'xor':
        a, b = args
        if type(a) is bool:
            return _neg(b) if a else b
        if type(b) is bool:
            return _neg(a) if b else a
        if abs(a) == abs(b):
            return a != b
        return op, args
    identity = op == 'and'
    seen = {}
    for arg in args:
        if type(arg) is bool:
            if arg != identity:
                return arg
        elif -arg in seen:
            return not identity
        else:
            seen[arg] = None
    if len(seen) < 2:
        return next(iter(seen), identity)
    return op, tuple(seen)


def _plan(p, narrow):
    c = CircuitCNF(p.ninputs, width_three=narrow, constant=False)
    literals = list(range(1, p.ninputs + 1))
    gates = {}
    for i, (op, args) in enumerate(p.gates, p.ninputs + 1):
        bit = _simplify(op, tuple(literals[j] for j in args))
        if isinstance(bit, tuple):
            gates[i] = bit
            bit = i
        literals.append(bit)
    root = p.output if type(p.output) is bool else literals[p.output]
    if type(root) is bool:
        if not root:
            c.clause(())
        return c, []

    # Push requirements through conjunctive positions, once per signed node.
    # Shared gates referenced inside a disjunction still need definitions.
    pending, asserted, clauses = [root], set(), []
    while pending:
        lit = pending.pop()
        if lit in asserted:
            continue
        if -lit in asserted:
            c.clause(())
            return c, []
        asserted.add(lit)
        if abs(lit) <= p.ninputs:
            clauses.append((lit,))
            continue
        op, args = gates[abs(lit)]
        if op == 'xor':
            a, b = args
            if lit < 0:
                b = -b
            clauses.extend(((a, b), (-a, -b)))
        else:
            row = args if lit > 0 else tuple(-x for x in args)
            if (op == 'and') == (lit > 0):
                pending.extend(reversed(row))
            else:
                clauses.append(row)

    needed = {abs(x) for row in clauses for x in row}
    for i in reversed(gates):
        if i in needed:
            needed.update(map(abs, gates[i][1]))
    wires = {i: i for i in range(1, p.ninputs + 1)}

    def translate(row):
        return tuple(wires[abs(x)] if x > 0 else -wires[-x] for x in row)

    for i, (op, args) in gates.items():
        if i not in needed:
            continue
        row = translate(args)
        if op == 'xor':
            wires[i] = c.xor_gate(*row)
        else:
            # AND via De Morgan. Binary folds avoid width-four gate clauses.
            row = row if op == 'or' else tuple(-x for x in row)
            if narrow:
                wire = row[0]
                for x in row[1:]:
                    wire = c.or_gate((wire, x))
            else:
                wire = c.or_gate(row)
            wires[i] = wire if op == 'or' else -wire
    for row in clauses:
        c.clause(translate(row))
    return c, sorted(i-1 for i in gates if i in needed)


def asserted_cnf(p, *, width_three):
    if not isinstance(p, CircuitSAT):
        raise ValueError('Expected a Boolean circuit.')
    c, defined = _plan(p, width_three)
    q = c.finish()

    def encode(word):
        if not p.accepts(word):
            raise ValueError('Circuit output must be true.')
        return c.evaluate(word)

    def decode(word):
        if not q.accepts(word):
            raise ValueError('Expected a satisfying assignment.')
        return tuple(word[:p.ninputs])

    return Reduction('asserted_cnf', 'circuit-sat', '3sat' if width_three else 'sat',
                     p, q, 'bijective', q.size, decode, encode, dict(defined=defined))
