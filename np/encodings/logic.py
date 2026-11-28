"""Constant folding and shared full gate definitions for CNF/count backends."""


class Logic:
    def __init__(self, backend):
        self.c = backend
        if backend.false is None:
            raise ValueError("logic requires a fixed false bit")
        self.false = backend.false
        self.true = -self.false
        self.gates = {}

    def clause(self, literals):
        values = set(literals)
        if self.true in values or any(-v in values for v in values):
            return
        values.discard(self.false)
        self.c.clause(tuple(sorted(values)))

    def and_(self, a, b):
        if self.false in (a, b) or a == -b:
            return self.false
        if a == self.true:
            return b
        if b == self.true or a == b:
            return a
        key = ("and",) + tuple(sorted((a, b)))
        if key not in self.gates:
            self.gates[key] = self.c.and_gate(*key[1:])
        return self.gates[key]

    def or_(self, *literals):
        values = set(literals)
        if self.true in values or any(-v in values for v in values):
            return self.true
        values.discard(self.false)
        if not values:
            return self.false
        if len(values) == 1:
            return next(iter(values))
        key = ("or",) + tuple(sorted(values))
        if key not in self.gates:
            self.gates[key] = self.c.or_gate(key[1:])
        return self.gates[key]

    def xor(self, a, b):
        if a == b:
            return self.false
        if a == -b:
            return self.true
        if a == self.false:
            return b
        if b == self.false:
            return a
        if a == self.true:
            return -b
        if b == self.true:
            return -a
        key = ("xor",) + tuple(sorted((a, b)))
        if key not in self.gates:
            self.gates[key] = self.c.xor_gate(*key[1:])
        return self.gates[key]
