"""Two-path version of the signed-clone SAT-to-Max-Cut construction."""

from np.families.cuts import MaxCut
from np.graphs import Graph
from np.reductions import Reduction
from np.transforms.cuts import cut_recipe, sat_to_cut


def compact_sat_to_cut(p, *, source_id="sat"):
    recipe = cut_recipe(p)
    if recipe["case"] != "general":
        return sat_to_cut(p,source_id=source_id)
    if source_id not in ("sat","3sat") or (source_id == "3sat" and not p.is_3cnf):
        raise ValueError("incompatible clause width")

    vertices = recipe["variables"]+1
    edges = []
    clones = []
    for (a,b), amount in sorted(recipe["coeff"].items()):
        if amount == 1:
            edges.append((a,b))
            continue
        negative = amount < 0
        for _ in range(abs(amount)):
            clone = vertices
            vertices += 1
            edges.append((a,clone))
            for _ in range(2):
                if negative:
                    u,v = vertices,vertices+1
                    edges.extend(((b,u),(u,v),(v,clone)))
                    vertices += 2
                else:
                    edges.extend(((b,vertices),(vertices,clone)))
                    vertices += 1
            clones.append((b,negative))

    hard = 2*(2*recipe["clones_positive"]+3*recipe["clones_negative"])
    threshold = recipe["threshold"]-recipe["hard"]+hard
    target = MaxCut(Graph(vertices,tuple(edges),False),threshold)
    assert vertices == recipe["variables"]+1+3*recipe["clones_positive"]+5*recipe["clones_negative"]
    assert len(edges) == recipe["direct"]+5*recipe["clones_positive"]+7*recipe["clones_negative"]

    def encode(w):
        if not p.accepts(w):
            raise ValueError("invalid source witness")
        result = [False,*w]
        for a,b,z in recipe["gates"]:
            assert z == len(result)
            result.append(result[abs(a)] == (a>0) or result[abs(b)] == (b>0))
        for b,negative in clones:
            result.append(result[b] != negative)
            path = (not result[b],result[b]) if negative else (not result[b],)
            result.extend(path*2)
        word = tuple(result)
        assert target.accepts(word)
        return word

    def decode(w):
        if not target.accepts(w):
            raise ValueError("invalid target witness")
        original = w[1:1+p.nvars]
        assert p.accepts(original) and encode(original) == w
        return original

    return Reduction("compact-sat-to-cut",source_id,"max-cut",p,target,"bijective",target.size,decode,encode)
