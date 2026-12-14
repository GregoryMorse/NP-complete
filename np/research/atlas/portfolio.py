"""Compare complete exact programs on the same input. No solver or count oracle."""
from collections import defaultdict
from dataclasses import dataclass
import csv
import json
from pathlib import Path

from np.atlas.constructions import make_step
from np.graphs import Graph
from np.lab import relation_ids
from np.reductions import Reduction
from np.registry import registry
from np.routing import candidate_paths, route_coverage, route_registry
from np.testing.fixtures import encode_instance

HERE = Path(__file__).resolve().parent
PORTFOLIO = 'exact-route-portfolio'
DIAGONAL = 'retained-identity'
PEEL = 'peel-perfect-triples'
RANK = 'rank-edgeless-colors'


def roster(data=None):
    """Include *all* shortest certified paths, all one/two-step paths, reviewed
    fallbacks, and the corresponding atlas implementations. Never sample paths.
    """
    data = registry() if data is None else data
    ids = data['frontier']['implemented_problem_ids']
    routes = route_registry()
    raw = route_coverage(len(ids), problem_ids=ids, data=data, routes=routes)
    index = {r['id']: tuple(r['steps']) for r in routes['routes']}
    approved = {(c['source'],c['target']): [index[x] for x in c['composed_fallbacks']]
                for c in raw['cells']}
    with (HERE/'comparisons.csv').open(encoding='utf-8', newline='') as f:
        for record in csv.DictReader(f):
            s, t = record['source'], record['target']
            for hops in (2,3,4):
                result = candidate_paths(s,t,data=data,max_hops=hops,limit=4096)
                if result['truncated']:
                    raise ValueError(f'Incomplete path enumeration for {s} -> {t}')
                if result['paths']:
                    break
            else:
                raise ValueError((s,t))
            paths = set(map(tuple,result['paths'])) | set(approved[s,t])
            paths.add(tuple(record['steps'].split()))
            if s == 'perfect-3-dimensional-matching':
                paths.update((PEEL, *p) for p in list(paths))
            if (s,t) == ('3-coloring','graph-coloring'):
                paths.add((RANK,))
            if len(paths) < 2:
                raise ValueError(f'Singleton comparison for {s} -> {t}')
            yield (s,t), sorted(paths, key=lambda p:(len(p),p))


def peel(p):
    """Every perfect witness uses a triple incident to a degree-one coordinate.
    Remove that triple, its three coordinates and its conflicts, to a fixed point.
    """
    from np.families.set_matching import PerfectThreeMatching
    if not isinstance(p, PerfectThreeMatching):
        raise TypeError('Perfect 3DM required')
    remaining = dict(enumerate(p.triples))
    forced = {}
    while remaining:
        supports = defaultdict(list)
        for i, row in remaining.items():
            for a, v in enumerate(row):
                supports[a,v].append(i)
        key = next((xs[0] for xs in supports.values() if len(xs)==1), None)
        if key is None:
            break
        forced[key] = remaining[key]
        for a,v in enumerate(forced[key]):
            for i in supports[a,v]:
                remaining.pop(i,None)
    # Retain even isolated coordinates. They certify infeasibility.
    deleted = [sorted(row[a] for row in forced.values()) for a in range(3)]
    def rename(row):
        return tuple(v-sum(x<v for x in deleted[a]) for a,v in enumerate(row))
    q = PerfectThreeMatching(p.part_size-len(forced), tuple(map(rename,remaining.values())))
    def decode(bits):
        word = [i in forced for i in range(len(p.triples))]
        for i,b in zip(remaining,bits,strict=True):
            word[i] = b
        return tuple(word)
    return Reduction(PEEL,p.kind,p.kind,p,q,'bijective',q.size,decode,
                     lambda bits:tuple(bits[i] for i in remaining))


def rank_colors(p):
    from np.families.coloring import Coloring
    if p.kind != '3-coloring':
        raise ValueError(p.kind)
    n = p.graph.nvertices
    if p.graph.edges or n < 2:
        return make_step('K25-color-inclusion-raw',p)
    q = Coloring(Graph(1,(),False), 3**n)
    def encode(word):
        k = 0
        for c in word:
            k = 3*k+c
        return (k,)
    def decode(word):
        k, = word
        out = []
        for _ in range(n):
            k,c = divmod(k,3)
            out.append(c)
        return tuple(reversed(out))
    return Reduction(RANK,p.kind,q.kind,p,q,'bijective',q.size,decode,encode)


def payload(p):
    return len(json.dumps(encode_instance(p),ensure_ascii=False,separators=(',',':'),
                          allow_nan=False).encode('utf-8'))


@dataclass(frozen=True)
class Candidate:
    steps: tuple
    reduction: Reduction
    cost: tuple


def tsp_bytes(n, zero_one):
    """Every matrix entry is one digit. Account for all brackets and commas."""
    from np.tsp import TSP
    header = TSP((), 0 if zero_one else n, 1 if zero_one else 2,
                 1 if zero_one else max(1,n.bit_length()))
    return payload(header) + (2*n*n + 2*n - 1 if n else 0)


def digits(n):
    """Total decimal digits of the integer labels 0 through n-1."""
    total, power = n, 10
    while power < n:
        total += n-power
        power *= 10
    return total


def graph_bytes(header, edges, endpoints):
    # The empty edge array already includes its outside brackets.
    return payload(header) + (4*edges-1+endpoints if edges else 0)


def cut_bytes(p, compact):
    """Price the soft contacts and their private wires without expanding paths."""
    from np.families.cuts import MaxCut
    from np.transforms.cuts import cut_recipe
    r = cut_recipe(p)
    if r['case'] != 'general':
        return None
    n = 1+r['variables']
    m = ends = 0
    threshold = r['threshold']-r['hard'] if compact else r['threshold']
    for (a,b), weight in sorted(r['coeff'].items()):
        direct = int(weight>0 if compact else weight==1)
        m += direct
        ends += direct*(len(str(a))+len(str(b)))
        for _ in range(abs(weight)-direct):
            paths = 2 if compact else r['priority']
            inner = 2 if compact else paths*(1 if weight>0 else 2)
            # One soft edge at the clone, and every internal vertex has degree two.
            m += 1+paths+inner
            ends += len(str(a)) + (1+paths)*len(str(n)) + paths*len(str(b))
            ends += 2*(digits(n+1+inner)-digits(n+1))
            n += 1+inner
            if compact:
                threshold += 4
    return graph_bytes(MaxCut(Graph(n,(),False),threshold),m,ends)


def partition_bytes(p,key):
    from np.encodings.normalization import normalized_clauses
    from np.families.partitions import CliquePartition
    from np.model import CNF
    from np.research.atlas.terminal import core
    from np.transforms.coloring import palette_construction
    p = core(p) if key.startswith('AT-min-') else p
    clauses = normalized_clauses(p)
    if () in clauses or (not clauses and (not p.nvars or key.endswith('-matching'))):
        return None
    g,_,_ = palette_construction(CNF(p.nvars,clauses))
    n = g.nvertices
    m = n*(n-1)//2 - len(g.edges)
    ends = (n-1)*digits(n)-sum(len(str(v)) for e in g.edges for v in e)
    return graph_bytes(CliquePartition(Graph(n,(),False),3),m,ends)


def compile_path(source,target,instance,steps,*,measure=False):
    if not steps or source not in relation_ids(instance):
        raise ValueError('Nonempty path and matching instance required')
    stages, sizes = [], []
    kind, p = source, instance
    for key in steps:
        if measure and len(stages)+1 == len(steps):
            size = None
            if target == 'tsp' and kind == 'undirected-hamiltonian-cycle' and key in ('H05','H05Z'):
                size = tsp_bytes(p.nvertices, key == 'H05Z')
            elif kind in ('sat','3sat'):
                base = key.removeprefix('AT-min-')
                if target == 'max-cut' and base == 'K25-cut-'+kind:
                    size = cut_bytes(p,key != base)
                elif target == 'vertex-clique-partition' and base in (
                        'CP01-'+kind+'-matching','CP01-'+kind+'-palette'):
                    size = partition_bytes(p,key)
            if size is not None:
                return size, sum(sizes)+size
        r = peel(p) if key == PEEL else rank_colors(p) if key == RANK else make_step(key,p)
        if (r.source_id != kind or r.source != p or r.counting != 'bijective' or
                r.encode is None or r.target.size != r.predicted_size):
            raise ValueError((source,target,key))
        p, kind = r.target, r.target_id
        sizes.append(payload(p))
        stages.append(r)
    if kind != target:
        raise ValueError('Wrong endpoint')
    if measure:
        return sizes[-1],sum(sizes)
    def encode(w):
        for r in stages:
            w = r.encode(w)
        return w
    def decode(w):
        for r in reversed(stages):
            w = r.decode(w)
        return w
    reduction = Reduction(PORTFOLIO,source,target,instance,p,'bijective',p.size,decode,encode,
                          dict(steps=list(steps),bytes=sizes))
    return Candidate(tuple(steps),reduction,(sizes[-1],sum(sizes)))


def frontier(costs):
    """All nondominated indices, preserving ties."""
    return [i for i,(a,b) in enumerate(costs)
            if not any(x<=a and y<=b and (x<a or y<b) for x,y in costs)]


def best(source,target,instance,*,output_weight=1,total_weight=0):
    """Minimize a nonnegative byte price, using total bytes to break output ties."""
    if any(type(w) is not int or w<0 for w in (output_weight,total_weight)):
        raise ValueError('Natural weights required')
    plans = dict(roster())[source,target]
    def price(steps):
        a,b = compile_path(source,target,instance,steps,measure=True)
        return (output_weight*a+total_weight*b,a,b)
    winner = min(plans,key=price)
    result = compile_path(source,target,instance,winner)
    if price(winner)[1:] != result.cost:
        raise AssertionError('Selected route price did not match emitted payload')
    return result
