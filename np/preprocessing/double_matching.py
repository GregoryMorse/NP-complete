"""An exact model partition for signed double-edge assignment encodings."""
from dataclasses import dataclass, field
from itertools import combinations, combinations_with_replacement
from math import isqrt
from typing import Iterable

from np.model import Assignment, Clause, CNF


def _index(a, b, stride):
    if a > b:
        a,b = b,a
    return a*stride+(b>>3), 1 << (b&7)


@dataclass(frozen=True)
class MatchingFiber:
    formula: CNF
    selected: tuple[int,...]
    inactive: Assignment

    def lift(self, bits: Assignment) -> Assignment:
        """Extend a 2-SAT model by setting all unselected edge literals false."""
        if len(bits)!=len(self.selected) or not self.formula.accepts(bits):
            raise ValueError("invalid fiber model")
        model = list(self.inactive)
        for l,b in zip(self.selected,bits):
            model[abs(l)-1] = (l>0)==b
        return tuple(model)


@dataclass(frozen=True)
class DoubleMatching:
    cells: tuple[tuple[tuple[int,int],...],...]
    inactive: Assignment
    conflicts: bytes = field(repr=False)

    def fiber(self, permutation: tuple[int,...]) -> MatchingFiber:
        """Select columns in row order. Keep both variables per matched cell."""
        k = len(self.cells)
        if len(permutation)!=k or set(permutation)!=set(range(k)):
            raise ValueError("expected a permutation of zero-based columns")
        selected = tuple(l for row,j in zip(self.cells,permutation) for l in row[j])
        clauses = [(2*i+1,2*i+2) for i in range(k)]
        stride = (len(self.inactive)+8)//8
        for i,j in combinations_with_replacement(range(2*k),2):
            byte,mask = _index(abs(selected[i]),abs(selected[j]),stride)
            if self.conflicts[byte] & mask:
                clauses.append((-i-1,-j-1))
        return MatchingFiber(CNF(2*k,tuple(clauses),2),selected,self.inactive)

    def project(self, model: Assignment) -> tuple[tuple[int,...],Assignment]:
        if len(model)!=len(self.inactive):
            raise ValueError("wrong assignment length")
        active = lambda l: model[abs(l)-1]==(l>0)
        cols = []
        for row in self.cells:
            used = [j for j,pair in enumerate(row) if any(map(active,pair))]
            if len(used)!=1:
                raise ValueError("expected exactly one active neighbor")
            cols.append(used[0])
        key = tuple(cols)
        f = self.fiber(key)
        bits = tuple(map(active,f.selected))
        if not f.formula.accepts(bits):
            raise ValueError("violated exclusion")
        return key,bits


def recover(n: int, clauses: Iterable[Clause]) -> DoubleMatching | None:
    """One pass over a validated CNF. Reject missing premises conservatively.

    A row means a long clause. Every variable must occur in two distinct
    rows with a consistent sign, and only with the opposite sign in binary
    exclusions. The incidence graph must be a complete bipartite graph
    with two parallel variables per cell. Every pair of different neighbors
    of a row must conflict across all choices of their two variables.
    """
    if n<8 or n>20000:
        return None
    k = isqrt(n//2)
    if n!=2*k*k:
        return None
    stride = (n+8)//8
    conflicts = bytearray((n+1)*stride)
    orientation = [0]*(n+1)
    ends = [[] for _ in range(n+1)]
    count = 0
    for clause in clauses:
        width = len(clause)
        if width not in (2,2*k):
            return None
        for l in clause:
            v = abs(l)
            if not 1<=v<=n:
                return None
            sign = -l if width==2 else l
            if orientation[v] and orientation[v]!=sign:
                return None
            orientation[v] = sign
            if width!=2:
                if len(ends[v])==2 or (ends[v] and ends[v][-1]==count):
                    return None
                ends[v].append(count)
        if width==2:
            byte,mask = _index(abs(clause[0]),abs(clause[1]),stride)
            conflicts[byte] |= mask
        else:
            count += 1
            if count>2*k:
                return None
    if count!=2*k or any(len(e)!=2 for e in ends[1:]):
        return None

    incident = [{} for _ in range(count)]
    for v,(i,j) in enumerate(ends[1:],1):
        incident[i].setdefault(j,[]).append(orientation[v])
        incident[j].setdefault(i,[]).append(orientation[v])
    right = sorted(incident[0])
    left = sorted(set(range(count))-set(right))
    if len(left)!=k:
        return None
    for i,neighbors in enumerate(incident):
        if sorted(neighbors)!=(right if i in left else left):
            return None
        if any(len(pair)!=2 for pair in neighbors.values()):
            return None
        for pair1,pair2 in combinations(neighbors.values(),2):
            for a in pair1:
                for b in pair2:
                    byte,mask = _index(abs(a),abs(b),stride)
                    if not conflicts[byte] & mask:
                        return None
    cells = tuple(tuple(tuple(incident[i][j]) for j in right) for i in left)
    return DoubleMatching(cells,tuple(l<0 for l in orientation[1:]),bytes(conflicts))
