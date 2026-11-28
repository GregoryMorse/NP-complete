"""Independent sum-product oracle for binary CNFs whose primal graph is a forest."""


def count_models(problem):
    unary=[[True,True] for _ in range(problem.nvars)]
    edges={};empty=False
    for row in problem.clauses:
        literals=set(row)
        if any(-lit in literals for lit in literals):continue
        variables=sorted({abs(lit)-1 for lit in literals})
        if len(variables)>2:raise ValueError('binary constraints required')
        if not variables:empty=True;continue
        if len(variables)==1:
            v=variables[0]
            for bit in (0,1):unary[v][bit]&=any(bool(bit)==(lit>0) for lit in literals)
        else:
            x,y=variables;table=edges.setdefault((x,y),[[True,True],[True,True]])
            for a in (0,1):
                for b in (0,1):table[a][b]&=any(bool(a if abs(lit)-1==x else b)==(lit>0) for lit in literals)
    adjacency=[[] for _ in range(problem.nvars)]
    for x,y in edges:adjacency[x].append(y);adjacency[y].append(x)
    seen=set();total=1
    for root in range(problem.nvars):
        if root in seen:continue
        parents={root:None};order=[root];seen.add(root)
        for vertex in order:
            for neighbor in adjacency[vertex]:
                if neighbor==parents[vertex]:continue
                if neighbor in seen:raise ValueError('primal graph is not a forest')
                parents[neighbor]=vertex;seen.add(neighbor);order.append(neighbor)
        counts={}
        for vertex in reversed(order):
            values=[int(v) for v in unary[vertex]]
            for child in adjacency[vertex]:
                if parents.get(child)!=vertex:continue
                x,y=sorted((vertex,child));table=edges[x,y]
                for a in (0,1):
                    values[a]*=sum(counts[child][b]*(table[a][b] if vertex==x else table[b][a]) for b in (0,1))
            counts[vertex]=values
        total*=sum(counts[root])
    return 0 if empty else total
