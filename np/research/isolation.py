"""Small, replayable unit-propagation certificates selecting one CNF model."""
from dataclasses import dataclass


@dataclass(frozen=True)
class IsolatedModel:
    pins: tuple
    values: tuple
    trace: tuple


def _assignment(problem,pins):
    pins=tuple(pins)
    if any(type(lit) is not int or not 1<=abs(lit)<=problem.nvars for lit in pins):
        raise ValueError('pins must be signed declared variable IDs')
    if len({abs(lit) for lit in pins})!=len(pins):raise ValueError('distinct pin variables required')
    return {abs(lit):lit>0 for lit in pins}


def _remaining(row,assigned):
    if any(abs(lit) in assigned and assigned[abs(lit)]==(lit>0) for lit in row):return None
    return {lit for lit in row if abs(lit) not in assigned}


def replay_isolation(problem,certificate):
    """Check each reason independently; no SAT search or model enumeration."""
    if len(certificate.values)!=problem.nvars or any(type(v) is not bool for v in certificate.values):
        raise ValueError('fixed Boolean model required')
    assigned=_assignment(problem,certificate.pins)
    for lit,row_index in certificate.trace:
        if type(lit) is not int or type(row_index) is not int or not 0<=row_index<len(problem.clauses):
            raise ValueError('invalid unit reason')
        if _remaining(problem.clauses[row_index],assigned)!={lit} or abs(lit) in assigned:
            raise ValueError('reason does not force this fresh literal')
        assigned[abs(lit)]=lit>0
    if len(assigned)!=problem.nvars:raise ValueError('pins do not force every declared variable')
    values=tuple(assigned[v] for v in range(1,problem.nvars+1))
    if values!=certificate.values or not problem.accepts(values):raise ValueError('invalid isolated model')
    return True


def isolate_by_units(problem,pins):
    """Produce a sufficient uniqueness certificate, not a minimum pin search."""
    pins=tuple(pins);assigned=_assignment(problem,pins);trace=[]
    while True:
        changed=False
        for i,row in enumerate(problem.clauses):
            remaining=_remaining(row,assigned)
            if remaining is None:continue
            if not remaining:raise ValueError('pins contradict the formula')
            if len(remaining)==1:
                lit=next(iter(remaining));assigned[abs(lit)]=lit>0;trace.append((lit,i));changed=True
        if not changed:break
    if len(assigned)!=problem.nvars:raise ValueError('pins leave unforced variables')
    certificate=IsolatedModel(pins,tuple(assigned[v] for v in range(1,problem.nvars+1)),tuple(trace))
    replay_isolation(problem,certificate)
    return certificate
