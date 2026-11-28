"""Optional clause-selection MIP; numerical bounds alone are not certificates."""
import time
from .spec import assignments, decoded_boundary, semantic_catalog, fibers, valid


def synthesize(spec, *, seconds=30.0, memory_mb=2000, node_dir=None):
    import gurobipy as gp
    if not 0 < seconds <= 3600 or not 256 <= memory_mb <= 2000:
        raise ValueError('bounded time and memory required')
    started = time.monotonic()
    env = gp.Env(empty=True)
    env.setParam('OutputFlag', 0)
    # These limits cover Gurobi allocations; the CLI also installs an OS cap.
    env.setParam('SoftMemLimit', memory_mb * 0.0006)
    env.setParam('MemLimit', memory_mb * 0.0007)
    env.start()
    model = None
    try:
        model = gp.Model(env=env)
        model.Params.Threads = 1
        model.Params.Seed = 0
        model.Params.TimeLimit = seconds
        model.Params.MIPGap = 0
        model.Params.MIPGapAbs = 0
        model.Params.NodefileStart = 0.125
        if node_dir is not None:
            model.Params.NodefileDir = str(node_dir)
        entries = semantic_catalog(spec)
        clauses = tuple(c for c, _ in entries)
        selected = model.addVars(len(clauses), vtype=gp.GRB.BINARY, name='clause')
        rows = [[] for _ in spec.relation]
        for row in assignments(spec):
            boundary = decoded_boundary(spec,row)
            killed = [i for i, (_, mask) in enumerate(entries) if mask & (1 << row)]
            total = gp.quicksum(selected[i] for i in killed)
            if not spec.relation[boundary]:
                model.addConstr(total >= 1)
            else:
                live = model.addVar(vtype=gp.GRB.BINARY, name=f'live_{row}')
                rows[boundary].append(live)
                for i in killed:
                    model.addConstr(live + selected[i] <= 1)
                model.addConstr(live + total >= 1)
        for wanted, group in zip(spec.relation, rows):
            if wanted:
                total = gp.quicksum(group)
                model.addConstr(total >= 1 if spec.contract == 'decision' else total == spec.factor)
        # Lexicographic clause/literal objective, exactly scalarized. The
        # weight exceeds every possible literal total in this finite catalog.
        weight = 1 + sum(map(len, clauses))
        model.setObjective(gp.quicksum((weight + len(c)) * selected[i]
                                      for i, c in enumerate(clauses)), gp.GRB.MINIMIZE)
        model.optimize()
        result = dict(backend='Gurobi', version=gp.gurobi.version(),
                      status_code=model.Status, has_incumbent=bool(model.SolCount),
                      numerical_solver_optimal=model.Status == gp.GRB.OPTIMAL,
                      independent_proof=False, elapsed_seconds=time.monotonic() - started,
                      model_variables=model.NumVars, model_constraints=model.NumConstrs,
                      model_nonzeros=model.NumNZs)
        if model.SolCount:
            chosen = tuple(c for i, c in enumerate(clauses) if selected[i].X > 0.5)
            if not valid(spec, fibers(spec, chosen)):
                raise AssertionError('numerical incumbent failed exact fiber check')
            result.update(clauses=chosen, objective_clauses=len(chosen),
                          objective_literals=sum(map(len, chosen)), lex_weight=weight,
                          numerical_scalar_objective=model.ObjVal,
                          numerical_scalar_bound=model.ObjBound)
        return result
    finally:
        if model is not None:
            model.dispose()
        env.dispose()
