"""Independent parameter maps, including actual width and constant cases.

These functions do not construct target instances or call a reduction. Symbolic
records are generated from the same family definitions in formula_spec below.
"""

import ast
import operator
import re


def entry_for_reduction(reduction):
    """Recover the constructor family for independent instance-level audits."""
    if reduction.metadata and 'classic_entry' in reduction.metadata:return reduction.metadata['classic_entry']
    key = reduction.id
    options = {}
    if key == "R01": fn = "identity"
    elif key == "R03": fn = "threecnf_to_cnf"
    elif key in ("R02P","R02D"):
        fn,options = "cnf_to_3cnf",{"parsimonious":key == "R02P"}
    elif key == "H00": fn = "graph_identity"
    elif key in ("H01","H01-3"):
        fn,options = "cycle_to_cnf",reduction.metadata
    elif key == "H02": fn = "directed_to_undirected"
    elif key in ("H03","H03D","H06","H06D"):
        fn = "cnf_to_undirected_cycle" if key.startswith("H06") else "cnf_to_directed_cycle"
        options = {"parsimonious":not key.endswith("D")}
    elif key == "H04D": fn = "undirected_to_directed"
    elif key in ("H05","H05Z"):
        fn,options = "hamiltonian_to_tsp",{"zero_one":key == "H05Z"}
    elif key == "H07": fn = "undirected_to_directed_bijective"
    elif key == "RB01":
        fn = "path_to_cycle"
        options = {"endpoint_sensitive": bool((reduction.metadata or {}).get("endpoint_sensitive"))}
    elif key == "T01": fn,options = "tsp_to_cnf",reduction.metadata["options"]
    else: return None
    return {"id":key,"source":reduction.source_id,"target":reduction.target_id,
            "function":fn,"options":options or {},"counting":reduction.counting}


def _expression(text, environment):
    """Small arithmetic/Boolean parser, without eval or arbitrary function calls."""
    text = re.sub(r"(?<![<>=!])=(?!=)","==",text).replace("^","**")
    binary = {ast.Add:operator.add,ast.Sub:operator.sub,ast.Mult:operator.mul,
              ast.FloorDiv:operator.floordiv,ast.Pow:operator.pow}
    compare = {ast.Eq:operator.eq,ast.NotEq:operator.ne,ast.Lt:operator.lt,
               ast.LtE:operator.le,ast.Gt:operator.gt,ast.GtE:operator.ge}
    def visit(node):
        if isinstance(node,ast.Constant): return node.value
        if isinstance(node,ast.Name): return environment[node.id]
        if isinstance(node,ast.UnaryOp) and isinstance(node.op,(ast.USub,ast.UAdd)):
            value = visit(node.operand)
            return -value if isinstance(node.op,ast.USub) else value
        if isinstance(node,ast.BinOp):
            left,right = visit(node.left),visit(node.right)
            if isinstance(node.op,ast.Div):
                if left % right: raise ValueError("nonintegral closed form")
                return left // right
            if type(node.op) in binary: return binary[type(node.op)](left,right)
        if isinstance(node,ast.Compare):
            values = [visit(node.left)]+[visit(v) for v in node.comparators]
            return all(compare[type(op)](a,b) for op,a,b in zip(node.ops,values,values[1:]))
        if isinstance(node,ast.BoolOp):
            values = [visit(v) for v in node.values]
            return all(values) if isinstance(node.op,ast.And) else any(values)
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and not node.keywords:
            functions = {"max":max,"min":min,"bit_length":int.bit_length}
            if node.func.id in functions: return functions[node.func.id](*(visit(a) for a in node.args))
        raise ValueError("unsupported formula expression")
    return visit(ast.parse(text,mode="eval").body)


def _path_root_incidences(graph):
    """Count eligible fresh-root attachments from source graph statistics."""
    n = graph.nvertices
    if graph.directed:
        heads = {v for _, v in graph.edges}
        tails = {u for u, _ in graph.edges}
        return {"S": n - len(heads) or n, "T": n - len(tails) or n}
    leaves = sum(len(neighbors) == 1 for neighbors in graph.adjacency)
    return {"D": 2 if leaves == 2 else n}


def evaluate_formula(spec, entry, source):
    """Evaluate the recorded symbolic piecewise expressions independently."""
    fn,options = entry["function"],entry.get("options",{})
    from .classic_sizes import FUNCTIONS,environment
    from . import set_sizes
    from .encodings import size_maps as family_maps
    from .encodings import boolean_sizes, constraint_sizes, graph_map_sizes, set_matching_sizes, deletion_sizes, partition_sizes, walk_sizes
    if fn in walk_sizes.FUNCTIONS:
        env=walk_sizes.environment(entry,source)
    elif fn in partition_sizes.FUNCTIONS:
        env=partition_sizes.environment(entry,source)
    elif fn in deletion_sizes.FUNCTIONS:
        env=deletion_sizes.environment(entry,source)
    elif fn in set_matching_sizes.FUNCTIONS:
        env=set_matching_sizes.environment(entry,source)
    elif fn in graph_map_sizes.FUNCTIONS:
        env=graph_map_sizes.environment(entry,source)
    elif fn in constraint_sizes.FUNCTIONS:
        env=constraint_sizes.environment(entry,source)
    elif fn in boolean_sizes.FUNCTIONS:
        env=boolean_sizes.environment(entry,source)
    elif fn in family_maps.FUNCTIONS:
        env=family_maps.environment(entry,source)
    elif fn in set_sizes.FUNCTIONS:
        env=set_sizes.environment(entry,source)
    elif fn in FUNCTIONS:
        env=environment(entry,source)
    elif hasattr(source,"nvars"):
        widths = list(map(len,source.clauses))
        env = {"n_s":source.nvars,"m_s":len(widths),"k_s":max(widths,default=0),
               "k_bound_s":source.width_bound,"L_s":sum(widths),"z_s":widths.count(0),
               "S":sum(max(w-3,0) for w in widths)}
    elif hasattr(source,"weights") and hasattr(source,"bit_width"):
        from math import comb
        v=source.nvertices
        strategy=options.get("degree_encoding","auto")
        strategy=("counter" if v>=(6 if options.get("width_three",False) else 8) else "direct") if strategy=="auto" else strategy
        w=source.bit_width+max(0,v-1).bit_length()
        h=(v-1)**2 if v>=6 else 0
        direct=strategy=="direct"
        active=v>=3 and source.budget<v*((1 << source.bit_width)-1)
        g=v*(3*v-8) if not direct and v>=4 else 0
        dm=v*((v-1)+comb(v-1,3)) if direct and v>=3 else v*(10*v-26) if v>=4 else 2*v
        dl=v*((v-1)*(v-2)+3*comb(v-1,3)) if direct and v>=3 else v*(23*v-61) if v>=4 else 2*v
        s=(v*(v-1)*max(v-5,0) if direct else 0)+h*max(v-2,0) if options.get("width_three",False) else 0
        raw_width=max(3 if active or g or v>=4 else 1,v+1 if h else 0,v-2 if direct else 0)
        env={"v_s":v,"P":v*(v-1)//2,"H":h,"G_d":g,"M_d":dm,"L_d":dl,
             "W":w,"A":v*(v-1)//2*w if active else 0,"C":w-1 if active else 0,
             "Z":w-source.budget.bit_count() if active else 0,"S":s,
             "R":v-1 if h else 0,"K":min(raw_width,3) if options.get("width_three",False) else raw_width}
        env.update(N_c=env["P"]+1+g+v*h+3*env["A"]+env["C"]+s,
                   M_c=1+dm+h*(4*v-2)+env["R"]+10*env["A"]+3*env["C"]+env["Z"]+3*s,
                   L_c=1+dl+h*(10*v-6)+env["R"]+30*env["A"]+7*env["C"]+2*env["Z"]+6*s)
    else:
        graph = getattr(source,"graph",source)
        v,e = graph.nvertices,len(graph.edges)
        env = {"v_s":v,"e_s":e,"a_s":e,"d_s":min(map(len,graph.adjacency),default=0)}
        if fn == "cycle_to_cnf":
            env.update(P=v*(v-1)//2,q=v*(v-1)-e*(1 if source.directed else 2),
                       r=int(options.get("root",True)),
                       h=(v-1)*(v-2)//2 if not source.directed and options.get("canonical_orientation",True) else 0,
                       S=2*v*max(v-3,0) if options.get("width_three",False) else 0)
        elif fn == "path_to_cycle" and options.get("endpoint_sensitive"):
            env.update(_path_root_incidences(graph))
        elif fn == "undirected_to_directed_bijective":
            env["P"] = env["d_s"]*(env["d_s"]-1)//2
    for case in spec["cases"]:
        condition = case["condition"]
        if condition.startswith("all ") or condition == "otherwise" or _expression(condition,env):
            result = {}
            for name,value in case["destination"].items():
                evaluated = (_expression(value,env) if isinstance(value,str) and value not in ("quotiented","retained") else value)
                result[name] = evaluated
                env[name+"_t"] = evaluated
            return result
    raise ValueError("parameter formula has no applicable case")


def _cnf(n, m, k, literals, bound=None):
    return {"n": n, "m": m, "k": k, "k_bound": bound, "L": literals,
            "variable_id_bits": max(1, n.bit_length()), "witness_bits": n}


def _graph(v, edges, directed):
    return {"n_v": v, "m_a" if directed else "m_e": edges,
            "directed": directed, "vertex_id_bits": max(1, (v-1).bit_length()),
            "loops": False, "parallel_edges": False, "cycle_rotation": "quotiented",
            "cycle_reversal": "retained" if directed else "quotiented"}


def split_extension_count(clause, assignment):
    """Exact 2-by-2 transfer-matrix fiber of the R02D auxiliary chain."""
    bits = tuple(assignment[abs(lit)-1] == (lit > 0) for lit in clause)
    if len(bits) <= 3:
        return int(any(bits))
    counts = [int(not bits[0]),int(bits[0])]
    for bit in bits[1:-2]:
        counts = [counts[0]+counts[1],counts[1]+(counts[0] if bit else 0)]
    return counts[1]+(counts[0] if bits[-2] or bits[-1] else 0)


def predict_parameters(entry, source):
    """Exact output vector from source statistics and registered options only."""
    fn, options = entry["function"], entry.get("options", {})
    from .classic_sizes import FUNCTIONS,predict
    from . import set_sizes
    from .encodings import size_maps as family_maps
    from .encodings import boolean_sizes, constraint_sizes, graph_map_sizes, set_matching_sizes, deletion_sizes, partition_sizes, walk_sizes
    if fn in walk_sizes.FUNCTIONS:return walk_sizes.predict(entry,source)
    if fn in partition_sizes.FUNCTIONS:return partition_sizes.predict(entry,source)
    if fn in deletion_sizes.FUNCTIONS:return deletion_sizes.predict(entry,source)
    if fn in set_matching_sizes.FUNCTIONS:return set_matching_sizes.predict(entry,source)
    if fn in graph_map_sizes.FUNCTIONS:return graph_map_sizes.predict(entry,source)
    if fn in constraint_sizes.FUNCTIONS:return constraint_sizes.predict(entry,source)
    if fn in boolean_sizes.FUNCTIONS:return boolean_sizes.predict(entry,source)
    if fn in family_maps.FUNCTIONS:return family_maps.predict(entry,source)
    if fn in set_sizes.FUNCTIONS:return set_sizes.predict(entry,source)
    if fn in FUNCTIONS:return predict(entry,source)
    if fn=="tsp_to_cnf":
        from .tsp_sizes import tsp_statistics
        stats=tsp_statistics(source,**options)
        return _cnf(stats["n"],stats["m"],stats["k"],stats["L"])
    if fn == "path_to_cycle":
        graph = source.graph
        v,e,directed = graph.nvertices,len(graph.edges),graph.directed
        if v < (1 if directed else 2):
            return _graph(2,2,True) if directed else _graph(3,3,False)
        incidences = (sum(_path_root_incidences(graph).values())
                      if options.get("endpoint_sensitive") else (2*v if directed else v))
        return _graph(v+1,e+incidences,directed)
    if fn in ("identity", "threecnf_to_cnf", "graph_identity"):
        return source.parameters.copy()
    if fn == "cnf_to_3cnf":
        n, m, literals = source.nvars, len(source.clauses), sum(map(len, source.clauses))
        k = max(map(len, source.clauses), default=0)
        excess = sum(max(len(c)-3, 0) for c in source.clauses)
        pars = options.get("parsimonious", True)
        return _cnf(n+excess, m+(3 if pars else 1)*excess, min(k,3), literals+(6 if pars else 2)*excess)
    if fn == "cycle_to_cnf":
        v = source.nvertices
        if v < (2 if source.directed else 3):
            return _cnf(0, 1, 0, 0)
        width_three = options.get("width_three", False)
        q = v*(v-1)-len(source.edges)*(1 if source.directed else 2)
        pairs = v*(v-1)//2
        r = int(options.get("root", True))
        h = (v-1)*(v-2)//2 if not source.directed and options.get("canonical_orientation", True) else 0
        s = 2*v*max(v-3,0) if width_three else 0
        return _cnf(v*v+s, 2*v+2*v*pairs+v*q+r+h+3*s,
                    min(v,3) if width_three else v, 2*v*v+4*v*pairs+2*v*q+r+2*h+6*s)
    if fn in ("cnf_to_directed_cycle", "cnf_to_undirected_cycle"):
        n, m, literals = source.nvars, len(source.clauses), sum(map(len, source.clauses))
        undirected = fn == "cnf_to_undirected_cycle"
        if any(not c for c in source.clauses):
            return _graph(0,0,not undirected)
        if n == 0 and m == 0:
            return _graph(3,3,False) if undirected else _graph(2,2,True)
        if m == 0:
            v, a = 3*n+1, 6*n+1
        elif options.get("parsimonious", True):
            v, a = 3*n+42*literals-32*m+17, 6*n+87*literals-66*m+34
        else:
            v, a = 3*n+3*literals+m+1, 6*n+8*literals+1
        return _graph(3*v,2*v+a,False) if undirected else _graph(v,a,True)
    if fn == "directed_to_undirected":
        v, a = source.nvertices, len(source.edges)
        return _graph(0,0,False) if v < 2 else _graph(3*v,2*v+a,False)
    if fn == "undirected_to_directed":
        return (_graph(0,0,True) if source.nvertices < 3 else
                _graph(source.nvertices,2*len(source.edges),True))
    if fn == "undirected_to_directed_bijective":
        v, e = source.nvertices, len(source.edges)
        d = min(map(len,source.adjacency), default=0)
        if v < 3 or d < 2:
            return _graph(0,0,True)
        if d <= 3:
            return _graph(v,2*e-2,True)
        p = d*(d-1)//2
        return _graph(v+11*p,2*(e-d)+24*p,True)
    if fn == "hamiltonian_to_tsp":
        v = source.nvertices
        if options.get('zero_one',True):
            return {"n_v":v, "m_e":v*(v-1)//2, "b_w":1, "B":0, "b_B":1,
                    "integer_payload_bits":v*(v-1)//2+1,
                    "signed_weights":False, "complete":True, "tour_sum_bound":v}
        b_budget = max(1,v.bit_length())
        return {"n_v":v, "m_e":v*(v-1)//2, "b_w":2, "B":v, "b_B":b_budget,
                "integer_payload_bits": v*(v-1)+b_budget,
                "signed_weights":False, "complete":True, "tour_sum_bound":3*v}
    raise ValueError(f"no exact parameter map for {fn}")


def _cnf_spec(n,m,k,literals,bound="None"):
    return {"n":n,"m":m,"k":k,"L":literals,"k_bound":bound,
            "variable_id_bits":"max(1,bit_length(n_t))","witness_bits":"n_t"}


def _graph_spec(v,edges,directed):
    return {"n_v":v,"m_a" if directed else "m_e":edges,"directed":directed,
            "vertex_id_bits":"max(1,bit_length(n_v_t-1))","loops":False,
            "parallel_edges":False,"cycle_rotation":"quotiented",
            "cycle_reversal":"retained" if directed else "quotiented"}


def formula_spec(entry):
    """JSON-safe closed forms; _s denotes source, _t destination parameters."""
    fn, options = entry["function"], entry.get("options", {})
    from .classic_sizes import FUNCTIONS,spec
    from . import set_sizes
    from .encodings import size_maps as family_maps
    from .encodings import boolean_sizes, constraint_sizes, graph_map_sizes, set_matching_sizes, deletion_sizes, partition_sizes, walk_sizes
    if fn in walk_sizes.FUNCTIONS:return walk_sizes.spec(entry)
    if fn in partition_sizes.FUNCTIONS:return partition_sizes.spec(entry)
    if fn in deletion_sizes.FUNCTIONS:return deletion_sizes.spec(entry)
    if fn in set_matching_sizes.FUNCTIONS:return set_matching_sizes.spec(entry)
    if fn in graph_map_sizes.FUNCTIONS:return graph_map_sizes.spec(entry)
    if fn in constraint_sizes.FUNCTIONS:return constraint_sizes.spec(entry)
    if fn in boolean_sizes.FUNCTIONS:return boolean_sizes.spec(entry)
    if fn in family_maps.FUNCTIONS:return family_maps.spec(entry)
    if fn in set_sizes.FUNCTIONS:return set_sizes.spec(entry)
    if fn in FUNCTIONS:return spec(entry)
    definitions = {}
    cases = []
    fiber = "1"
    def case(condition, vector):
        cases.append({"condition":condition,"destination":vector})
    if fn in ("identity","threecnf_to_cnf"):
        case("all valid source instances",_cnf_spec("n_s","m_s","k_s","L_s","k_bound_s"))
    elif fn=="tsp_to_cnf":
        degree=options.get("degree_encoding","auto")
        three=options.get("width_three",False)
        definitions={"degree_encoding":degree,"P":"v_s*(v_s-1)/2",
                     "H":"(v_s-1)^2 if v_s>=6, else 0","W":"b_w_s+ceil(log2(v_s))",
                     "active":"B_s < v_s*(2^b_w_s-1)","A":"P*W if active, else 0",
                     "C":"W-1 if active, else 0","Z":"W-popcount(B_s) if active, else 0",
                     "G_d":"direct: 0; counter v>=4: v_s*(3*v_s-8); counter v=3: 0",
                     "M_d":"direct: v_s*((v_s-1)+choose(v_s-1,3)); counter v>=4: v_s*(10*v_s-26); counter v=3: 2*v_s",
                     "L_d":"direct: v_s*((v_s-1)*(v_s-2)+3*choose(v_s-1,3)); counter v>=4: v_s*(23*v_s-61); counter v=3: 2*v_s",
                     "S":"0" if not three else "v_s*(v_s-1)*max(v_s-5,0) for direct degree clauses, plus H*(v_s-2) for reachability clauses",
                     "R":"v_s-1 if H>0, else 0",
                     "K":"min(raw_width,3) for 3sat, raw_width for SAT; raw_width=v_s+1 for v_s>=6, else 3 if active or v_s>=4, else 1",
                     "auto_degree":"minimize literal occurrences among implemented degree forms: counter from v_s=8 for SAT, v_s=6 for 3sat; direct below. Other Pareto objectives retain both forms."}
        case("v_s<3",_cnf_spec("0","1","0","0"))
        case("v_s>=3",_cnf_spec("P+1+G_d+v_s*H+3*A+C+S",
             "1+M_d+H*(4*v_s-2)+R+10*A+3*C+Z+3*S","K",
             "1+L_d+H*(10*v_s-6)+R+30*A+7*C+2*Z+6*S"))
    elif fn == "path_to_cycle":
        directed = entry["source"] == "directed-hamiltonian-path"
        case("v_s=0" if directed else "v_s<2",_graph_spec("2" if directed else "3","2" if directed else "3",directed))
        arcs_or_edges = "a_s+2*v_s" if directed else "e_s+v_s"
        if options.get("endpoint_sensitive"):
            if directed:
                definitions = {"S": "number of zero-indegree vertices, or v_s if none",
                               "T": "number of zero-outdegree vertices, or v_s if none"}
                arcs_or_edges = "a_s+S+T"
            else:
                definitions = {"D": "2 if exactly two source vertices have degree one, otherwise v_s"}
                arcs_or_edges = "e_s+D"
        case("otherwise",_graph_spec("v_s+1",arcs_or_edges,directed))
    elif fn == "graph_identity":
        directed = entry["source"] == "directed-hamiltonian-cycle"
        case("all valid source instances",_graph_spec("v_s","a_s" if directed else "e_s",directed))
    elif fn == "cnf_to_3cnf":
        pars = options.get("parsimonious",True)
        definitions = {"h_j":"number of source clauses of raw width j",
                       "S":"sum_j h_j*max(j-3,0)"}
        case("all valid source instances",_cnf_spec("n_s+S","m_s+3*S" if pars else "m_s+S",
                                                    "min(k_s,3)","L_s+6*S" if pars else "L_s+2*S"))
        if not pars:
            fiber = "product_C E_C(A); short satisfied C: E_C=1; long C: e(l1)^T product_(i=2..w-2) T(li) (l(w-1) OR l(w),1)^T; T(0)=[[1,0],[1,1]], T(1)=[[1,1],[1,1]]"
    elif fn == "cycle_to_cnf":
        directed = entry["source"] == "directed-hamiltonian-cycle"
        three = options.get("width_three",False)
        rooted = options.get("root",True)
        oriented = options.get("canonical_orientation",True)
        definitions = {"P":"v_s*(v_s-1)/2", "q":"v_s*(v_s-1)-"+("a_s" if directed else "2*e_s"),
                       "r":int(rooted), "h":0 if directed or not oriented else "(v_s-1)*(v_s-2)/2",
                       "S":"2*v_s*max(v_s-3,0)" if three else "0"}
        case("v_s<2" if directed else "v_s<3",_cnf_spec("0","1","0","0"))
        case("otherwise",_cnf_spec("v_s^2+S","2*v_s+2*v_s*P+v_s*q+r+h+3*S",
                                    "min(v_s,3)" if three else "v_s",
                                    "2*v_s^2+4*v_s*P+2*v_s*q+r+2*h+6*S"))
        fiber = ("1" if rooted else "v_s") if directed else ("1" if oriented else "2" if rooted else "2*v_s")
    elif fn in ("cnf_to_directed_cycle","cnf_to_undirected_cycle"):
        undirected = fn == "cnf_to_undirected_cycle"
        pars = options.get("parsimonious",True)
        definitions = {"z_s":"number of source empty clauses", "L_s":"sum of raw clause widths"}
        case("z_s>0",_graph_spec("0","0",not undirected))
        case("n_s=m_s=0",_graph_spec("3" if undirected else "2","3" if undirected else "2",not undirected))
        case("m_s=0 and n_s>0",_graph_spec("9*n_s+3" if undirected else "3*n_s+1",
                                                           "12*n_s+3" if undirected else "6*n_s+1",not undirected))
        if pars:
            v,a = (("9*n_s+126*L_s-96*m_s+51","12*n_s+171*L_s-130*m_s+68") if undirected else
                   ("3*n_s+42*L_s-32*m_s+17","6*n_s+87*L_s-66*m_s+34"))
        else:
            v,a = (("9*n_s+9*L_s+3*m_s+3","12*n_s+14*L_s+2*m_s+3") if undirected else
                   ("3*n_s+3*L_s+m_s+1","6*n_s+8*L_s+1"))
            fiber = "product_C t_C(A), t_C(A)=number of true literal occurrences of C under A"
        case("m_s>0 and z_s=0",_graph_spec(v,a,not undirected))
    elif fn == "directed_to_undirected":
        case("v_s<2",_graph_spec("0","0",False))
        case("v_s>=2",_graph_spec("3*v_s","2*v_s+a_s",False))
    elif fn == "undirected_to_directed":
        case("v_s<3",_graph_spec("0","0",True))
        case("v_s>=3",_graph_spec("v_s","2*e_s",True))
        fiber = "2"
    elif fn == "undirected_to_directed_bijective":
        definitions = {"d_s":"minimum source vertex degree; 0 for empty graph",
                       "P":"d_s*(d_s-1)/2", "anchor":"lowest-ID vertex of degree d_s"}
        case("v_s<3 or d_s<2",_graph_spec("0","0",True))
        case("v_s>=3 and 2<=d_s<=3",_graph_spec("v_s","2*e_s-2",True))
        case("d_s>=4",_graph_spec("v_s+11*P","2*(e_s-d_s)+24*P",True))
    elif fn == "hamiltonian_to_tsp":
        if options.get('zero_one',True):
            case("all valid source instances",{"n_v":"v_s","m_e":"v_s*(v_s-1)/2","b_w":"1","B":"0",
                 "b_B":"1","integer_payload_bits":"v_s*(v_s-1)/2+1",
                 "signed_weights":False,"complete":True,"tour_sum_bound":"v_s"})
        else:
            case("all valid source instances",{"n_v":"v_s","m_e":"v_s*(v_s-1)/2","b_w":"2","B":"v_s",
                 "b_B":"max(1,bit_length(v_s))","integer_payload_bits":"v_s*(v_s-1)+max(1,bit_length(v_s))",
                 "signed_weights":False,"complete":True,"tour_sum_bound":"3*v_s"})
    else:
        raise ValueError(f"missing symbolic formula for {fn}")
    return {"id":entry["id"],"source":entry["source"],"target":entry["target"],
            "counting":entry["counting"],"definitions":definitions,"cases":cases,
            "fiber_per_source_witness":fiber,"optimality_status":entry.get("optimality_status","baseline_not_literature_optimality_audited"),
            "predictor":"np.formulas.predict_parameters","evidence":entry.get("evidence","")}
