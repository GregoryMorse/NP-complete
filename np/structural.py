"""Periodic Hamiltonian reasoning inside SAT, with checked clause reasons.

Candidate module discovery can be heuristic. Binding requires the complete
known encoding under an injective signed renaming, so learned cuts are sound
for the host CNF. This is a research DPLL hook, not a competitive CDCL engine.
"""

from dataclasses import dataclass
from itertools import product

from .model import CNF
from .solvers import _choose,_condition,_normalize,_propagate
from .tsp import TSP,tsp_to_cnf


@dataclass(frozen=True)
class SubtourReason:
    cycle: tuple[int,...]
    clause: tuple[int,...]


@dataclass
class StructuralStats:
    nodes:int=0
    decisions:int=0
    boolean_conflicts:int=0
    structural_calls:int=0
    reasons:int=0
    learned_clauses:int=0
    structural_conflicts:int=0


class HamiltonianModule:
    def __init__(self,reduction,host:CNF,*,literal_map=None):
        if reduction.id!="T01" or not isinstance(reduction.source,TSP):
            raise ValueError("a verified TSP/Hamiltonian circuit encoding is required")
        options=reduction.metadata["options"]
        expected=tsp_to_cnf(reduction.source,**options)
        if expected.target!=reduction.target:
            raise ValueError("candidate encoding does not match the verified constructor")
        nvars=expected.target.nvars
        mapping=({v:v for v in range(1,nvars+1)} if literal_map is None else dict(literal_map))
        if set(mapping)!=set(range(1,nvars+1)) or any(type(x) is not int or not 0<abs(x)<=host.nvars for x in mapping.values()):
            raise ValueError("full valid signed variable map required")
        if len({abs(x) for x in mapping.values()})!=nvars:
            raise ValueError("module mapping must be injective")
        transformed=tuple(tuple(mapping[abs(lit)]*(1 if lit>0 else -1) for lit in clause)
                          for clause in expected.target.clauses)
        if not set(_normalize(transformed))<=set(_normalize(host.clauses)):
            raise ValueError("host does not contain the complete certified module")
        self.problem=host
        self.nvertices=reduction.source.nvertices
        self.edge_literals=tuple((edge,mapping[variable])
                                 for edge,variable in expected.metadata["edge_variables"].items())
        self._edge_literal=dict(self.edge_literals)

    def verify_reason(self,reason):
        cycle=reason.cycle
        if not (3<=len(cycle)<self.nvertices and len(set(cycle))==len(cycle)
                and all(type(v) is int and 0<=v<self.nvertices for v in cycle)):
            return False
        expected=tuple(sorted(-self._edge_literal[tuple(sorted((u,cycle[(i+1)%len(cycle)])))]
                              for i,u in enumerate(cycle)))
        return tuple(sorted(reason.clause))==expected

    def reasons(self,assigned):
        adjacency=[[] for _ in range(self.nvertices)]
        def value(literal):
            return assigned[abs(literal)]==(literal>0) if abs(literal) in assigned else None
        for (u,v),literal in self.edge_literals:
            if value(literal) is True:
                adjacency[u].append(v)
                adjacency[v].append(u)
        remaining={u for u,row in enumerate(adjacency) if row}
        while remaining:
            root=min(remaining)
            component={root}
            stack=[root]
            remaining.remove(root)
            while stack:
                u=stack.pop()
                for v in adjacency[u]:
                    if v not in component:
                        component.add(v)
                        remaining.discard(v)
                        stack.append(v)
            if not 3<=len(component)<self.nvertices or any(len(adjacency[u])>2 for u in component):continue
            ends=sorted(u for u in component if len(adjacency[u])==1)
            if len(ends)==2:
                start=ends[0]
                closing=self._edge_literal[tuple(ends)]
                if value(closing) is False:continue
            elif not ends and all(len(adjacency[u])==2 for u in component):start=min(component)
            else:continue
            path=[start]
            previous=None
            current=start
            while True:
                options=[v for v in sorted(adjacency[current]) if v!=previous and v!=start]
                if not options:break
                following=options[0]
                path.append(following)
                previous,current=current,following
            if len(path)!=len(component):raise AssertionError("selected path traversal invariant failed")
            cycle=tuple(path)
            clause=tuple(sorted(-self._edge_literal[tuple(sorted((u,cycle[(i+1)%len(cycle)])))]
                                for i,u in enumerate(cycle)))
            reason=SubtourReason(cycle,clause)
            if not self.verify_reason(reason):raise AssertionError("subtour certificate failed")
            yield reason


def models_with_structure(problem:CNF,modules=(),*,check_every=8,stats=None):
    """Complete counting-safe DPLL with optional periodic certified checks."""
    if type(check_every) is not int or check_every<1:raise ValueError("positive check interval required")
    modules=tuple(modules)
    from .linear_transfer import LinearModule
    if any(not isinstance(module,(HamiltonianModule,LinearModule)) or module.problem!=problem for module in modules):
        raise ValueError("every module must be certified for this exact host CNF")
    stats=StructuralStats() if stats is None else stats
    learned=[]
    known=set(_normalize(problem.clauses))

    def condition(clause,assigned):
        if any(abs(lit) in assigned and assigned[abs(lit)]==(lit>0) for lit in clause):return None
        return tuple(lit for lit in clause if abs(lit) not in assigned)

    def search(clauses,assigned,epoch):
        stats.nodes+=1
        added=[]
        for clause in learned[epoch:]:
            residual=condition(clause,assigned)
            if residual is not None:added.append(residual)
        due=bool(modules) and (stats.nodes-1)%check_every==0
        if due:
            for module in modules:
                stats.structural_calls+=1
                for reason in module.reasons(assigned):
                    stats.reasons+=1
                    if not module.verify_reason(reason):raise AssertionError("invalid learned reason")
                    clause=tuple(sorted(reason.clause))
                    if clause not in known:
                        known.add(clause)
                        learned.append(clause)
                        stats.learned_clauses+=1
                    residual=condition(clause,assigned)
                    if residual==():
                        stats.structural_conflicts+=1
                        return
                    if residual is not None:added.append(residual)
        if added:clauses=_normalize(clauses+tuple(added))
        residual=_propagate(clauses,assigned)
        if residual is None:
            stats.boolean_conflicts+=1
            return
        epoch=len(learned)
        if not residual:
            free=tuple(v for v in range(1,problem.nvars+1) if v not in assigned)
            for bits in product((False,True),repeat=len(free)):
                complete=assigned|dict(zip(free,bits))
                yield tuple(complete[v] for v in range(1,problem.nvars+1))
            return
        variable=_choose(residual)
        stats.decisions+=1
        for value in (False,True):
            literal=variable if value else -variable
            yield from search(_condition(residual,literal),assigned|{variable:value},epoch)

    yield from search(_normalize(problem.clauses),{},0)
