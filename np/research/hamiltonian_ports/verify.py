"""Audit guarded traversal proofs and independently enumerate Python port layouts."""

from itertools import product
import json
from math import prod
from pathlib import Path

from np.graphs import Graph, brute_cycles, cycles, dfs_cycles
from np.hamiltonian import _encode_ports, _logical_cycle, _port_graph
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.lean_checked_replay import checked_build


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAME = 'GuardedPortProofAudit'
MODULES = ('PortCodec', 'PortLabels', 'PortCosts')
RECEIPT = 'results/hamiltonian-guarded-ports-lean.json'
PROOFS = tuple(f'NPFormal.{module}.{decl}' for module, declarations in (
    ('PortTraversal', ('fromTraversal','guard_touches','slot','mandatory_slot')),
    ('PortEndpoints', ('ordered_row',)),
    ('PortChain', ('direction_constant','clause_once')),
    ('GuardedRows', ('Layout.exact','Layout.optional')),
    ('GuardedClauses', ('Layout.exact_clauses','Layout.optional_clauses')),
    ('GuardedUniqueness', ('exact_successor_unique','exact_traversal_injective')),
    ('PortSplice', ('mem_insert','nodup_insert','insert_chain','compile')),
    ('PortCodec', ('Skeleton.assignment_eq','exact','decision')),
    ('PortLabels', ('next_row','ordered_rows','row_at','row_before_clauses','labels_nodup','vertices')),
    ('PortCosts', ('arc_minimum','attained','emitted_counts')),
) for decl in declarations)

PRIMITIVES = [f'H{kind}{variant}-{source}' for kind, variant, source in
              product(('03','06'), ('','D'), ('sat','3sat'))]


def logical_graph(target, layout):
    n = layout['logical_vertices']
    if target.directed:
        assert target.nvertices == n
        return target
    internal = {edge for v in range(n) for edge in ((3*v,3*v+1),(3*v+1,3*v+2))}
    assert target.nvertices == 3*n and internal <= set(target.edges)
    remaining = set(target.edges) - internal
    assert all({u%3,v%3} == {0,2} for u,v in remaining)
    arcs = tuple((u//3,v//3) if u%3 == 2 else (v//3,u//3) for u,v in remaining)
    return Graph(n,arcs)


def check_layout(graph, layout, clauses, mandatory, pattern, layouts=None):
    order,rows = layout['row_order'],layout['rows']
    cv,bridges,t = layout['clause_vertices'],layout['connectors'],layout['terminal']
    slots = {label:[] for label in order}
    for c,clause in enumerate(clauses):
        for lit in clause:
            slots[abs(lit)].append((c,lit>0))
    assert slots == layout['occurrences']
    assert len(cv) == len(clauses) and len(bridges) == max(len(order)-1,0)
    labels = [0,*(u for label in order for u in rows[label]),*cv,*bridges,t]
    assert labels == list(range(graph.nvertices))
    incoming = [set() for _ in labels]
    outgoing = [set(neighbors) for neighbors in graph.adjacency]
    for u,v in graph.edges:
        incoming[v].add(u)
    clause_in = {u:set() for u in cv}
    clause_out = {u:set() for u in cv}
    assert outgoing[t] == {0} and incoming[0] == {t}
    if not order:
        assert outgoing[0] == {t} and incoming[t] == {0}
    for v,before,after in zip(order,(0,*bridges),(*bridges,t)):
        row = rows[v]
        assert len(row) == 3*len(slots[v])+2
        assert outgoing[before] == incoming[after] == {row[0],row[-1]}
        for end,interior in ((row[0],row[1]),(row[-1],row[-2])):
            assert incoming[end] == {before,interior}
            assert outgoing[end] == {after,interior}
        for i,(c,pos) in enumerate(slots[v]):
            left,a,b,right,after_right = row[3*i:3*i+5]
            assert incoming[right] == outgoing[right] == {b,after_right}
            if not pos:
                left,a,b,right = right,b,a,left
            x = cv[c]
            local = (left,a,b,right,x)
            for idx,port in ((1,a),(2,b)):
                assert incoming[port] == {local[u] for u,w in pattern if w == idx}
                assert outgoing[port] == {local[w] for u,w in pattern if u == idx}
            clause_in[x].add(a)
            clause_out[x].add(b)
            assert (b in outgoing[a]) == (not mandatory)
    for c in cv:
        assert incoming[c] == clause_in[c] and outgoing[c] == clause_out[c]
    r,s,c = len(order),sum(map(len,clauses)),len(clauses)
    assert graph.nvertices == (3*r+3*s+c+1 if r else 2+c)
    assert len(graph.edges) == (6*r+(7 if mandatory else 8)*s+1 if r else 2)
    if layouts is not None:
        profile = (tuple(len(slots[v]) for v in order),len(cv))
        observed = [[list(rows[v]) for v in order],list(cv),list(bridges),[t]]
        assert layouts.setdefault(profile,observed) == observed


def raw_cases():
    yield (),()
    yield (7,),()
    yield (8,4,2),()
    for order in ((7,), (8,4)):
        alphabet = tuple(x for v in order for x in (v,-v))
        for width in range(4):
            for clause in product(alphabet,repeat=width):
                yield order,(clause,)
        for one in alphabet:
            for two in alphabet:
                yield order,((one,two),(one,-two))
    # Three rows, both signs, repeated occurrences and unavoidable obligations.
    yield (3,1,2),((1,-3,2),(-2,3,1))
    yield (3,1,2),((-1,-1,3),(2,2,-3))


def assignments(order):
    for bits in product((False,True),repeat=len(order)):
        yield dict(zip(order,bits))


def matches(values, clauses):
    return [sum(values[abs(lit)] == (lit>0) for lit in c) for c in clauses]


def counted_ports(patterns, splices, layouts):
    stats = dict(raw_profiles=0,target_cycles=0,permutation_inventories=0,raw_strict_profiles=0,
                 corruption_rejections=0,unsat_profiles=0)
    for order,clauses in raw_cases():
        for mandatory,undirected in product((True,False),repeat=2):
            target,layout = _port_graph(order,clauses,mandatory=mandatory,undirected=undirected)
            logical = logical_graph(target,layout)
            check_layout(logical,layout,clauses,mandatory,patterns[not mandatory],layouts)
            # The logical oracle only follows ordinary adjacency. The undirected
            # inventory is tracked separately to exercise contraction and rooting.
            found = list(cycles(target))
            oracle = (list(dfs_cycles(logical,reachability=False,connectivity=False)) if undirected
                      else list(dfs_cycles(logical,connectivity=False)))
            assert len(found) == len(set(found)) == len(oracle)
            assert {_logical_cycle(w,layout) for w in found} == set(oracle)
            if target.nvertices <= 8:
                assert set(found) == set(brute_cycles(target))
                stats['permutation_inventories'] += 1
            fibers = {}
            for w in found:
                logical_word = _logical_cycle(w,layout)
                assert logical.accepts(logical_word) and target.accepts(w)
                rank = {label:i for i,label in enumerate(logical_word)}
                bits = tuple(rank[layout['rows'][v][0]] < rank[layout['rows'][v][-1]] for v in order)
                fibers[bits] = fibers.get(bits,0)+1
                base = [0]
                for j,(v,bit) in enumerate(zip(order,bits)):
                    row = layout['rows'][v]
                    base.extend(row if bit else row[::-1])
                    if j<len(layout['connectors']):
                        base.append(layout['connectors'][j])
                base.append(layout['terminal'])
                detours = [(logical_word[rank[c]-1],c) for c in layout['clause_vertices']]
                splices.append((base,detours,list(logical_word)))
            for values in assignments(order):
                counts = matches(values,clauses)
                expected = int(all(c==1 for c in counts)) if mandatory else prod(counts)
                assert fibers.get(tuple(values.values()),0) == expected
                if mandatory and expected:
                    assert _encode_ports(target,layout,values) in found
            stats['raw_profiles'] += 1
            stats['target_cycles'] += len(found)
            stats['unsat_profiles'] += not found
            stats['raw_strict_profiles'] += len(found)>len(fibers)
    # Both repairs would otherwise invalidate the local traversal hypotheses.
    for mandatory in (False,True):
        graph,layout = _port_graph((1,2),((1,2),),mandatory=mandatory)
        a = layout['rows'][1][1]
        foreign = layout['rows'][2][2]
        for arcs in (tuple(e for e in graph.edges if e != (a,layout['clause_vertices'][0])),
                     (*graph.edges,(a,foreign))):
            try:
                check_layout(Graph(graph.nvertices,arcs),layout,((1,2),),mandatory,patterns[not mandatory])
            except AssertionError:
                stats['corruption_rejections'] += 1
            else:
                raise AssertionError('malformed port layout passed')
    assert stats['raw_strict_profiles'] > 0 and stats['corruption_rejections'] == 4
    return stats


def production_cases():
    yield CNF(0,())
    yield CNF(0,((),))
    yield CNF(2,())
    yield CNF(2,((),(1,2)))
    yield CNF(1,((1,),(-1,)))
    yield CNF(2,((1,2),))
    yield CNF(2,((1,1,-1),))
    yield CNF(2,((-1,2),(1,),(2,)))
    yield CNF(4,((1,2,3,4),))
    signs = tuple(tuple((i+1)*s for i,s in enumerate(row)) for row in product((-1,1),repeat=3))
    for clause in signs:
        yield CNF(3,(clause,))
    yield CNF(3,signs)


def registered_profiles(patterns, layouts):
    stats = dict(registered_profiles=0,complete_targets=0,forward_pairs=0,registered_strict_profiles=0,
                 constants=0)
    for key in PRIMITIVES:
        mandatory = 'D' not in key
        for source in production_cases():
            if key.endswith('3sat') and not source.is_3cnf:
                continue
            built = build_reduction(key,source)
            target,layout = built.target,built.metadata or {}
            assert target.size == built.predicted_size
            if 'rows' in layout:
                clauses = layout['constraints'] if mandatory else source.clauses
                check_layout(logical_graph(target,layout),layout,clauses,mandatory,patterns[not mandatory],layouts)
            else:
                stats['constants'] += 1
            words = {bits for bits in product((False,True),repeat=source.nvars) if source.accepts(bits)}
            found = set(cycles(target))
            assert {built.decode(w) for w in found} == words
            if mandatory:
                assert {built.encode(w) for w in words} == found and len(words) == len(found)
            else:
                assert len(words) <= len(found)
                if 'rows' in layout:
                    counts = sum(prod(matches(dict(enumerate(bits,1)),source.clauses)) for bits in words)
                    assert counts == len(found)
            stats['registered_profiles'] += 1
            stats['complete_targets'] += 1
            stats['forward_pairs'] += len(words) if mandatory else 0
            stats['registered_strict_profiles'] += len(found)>len(words)
    assert stats['registered_strict_profiles'] > 0
    return stats


def verify_splices(replay, prelude, profiles):
    prelude += '''
def expand (base : List Nat) (links : List (Nat × Nat)) :=
  NPFormal.PortSplice.insert (fun v => (links.find? (fun pair => pair.1 == v)).map Prod.snd) base

def expandBatch (_label : String) (cases : List (List Nat × List (Nat × Nat))) : IO Unit :=
  IO.println (Lean.toJson (cases.map fun (base,links) => expand base links)).compress
'''
    # Directed and undirected layouts can contract to the same word.
    cases = {}
    for base,links,word in profiles:
        assert cases.setdefault((tuple(base),tuple(links)),word) == word
    inputs = [(list(base),list(links)) for base,links in cases]
    batches = [inputs[i:i+100] for i in range(0,len(inputs),100)]
    calls = [f'  expandBatch "splice-{i}" {batch}' for i,batch in enumerate(batches)]
    actual = [word for group in replay(prelude,calls,1) for word in group]
    assert actual == list(cases.values())
    return len(cases)


def verify_labels(replay, prelude, profiles):
    prelude += '''
open NPFormal.PortLabels

def emitLabels (widths : List Nat) (m : Nat) :=
  (rowsFrom 1 widths, List.range' (clauseStart widths) m,
    List.range' (connectorStart widths m) (widths.length-1), [terminal widths m])

def labelBatch (_label : String) (cases : List (List Nat × Nat)) : IO Unit :=
  IO.println (Lean.toJson (cases.map fun (widths,m) =>
    let (a,b,c,d) := emitLabels widths m
    Lean.Json.arr #[Lean.toJson a,Lean.toJson b,Lean.toJson c,Lean.toJson d])).compress
'''
    cases = [(list(widths),clauses) for widths,clauses in profiles]
    actual, = replay(prelude,[f'  labelBatch "label layouts" {cases}'],1)
    assert actual == list(profiles.values())
    return len(cases)


def main():
    memory = limit_memory(1450)
    imports = ''.join(f'import {module}\n' for module in MODULES)
    with checked_build(ROOT,modules=MODULES,local_roots=(HERE,ROOT/'research/hamiltonian_guarded_ports'),
                       inputs=('research/hamiltonian_ports/verify.py','hamiltonian.py','graphs.py','model.py'),
                       receipts=(),namespace=NAME,generated=imports,declarations=PROOFS) as (replay,metadata):
        lines = [
            f'  IO.println (Lean.toJson ((NPFormal.PortCosts.required {str(o).lower()}).map '
            '(fun (u,v) => (u.val,v.val)))).compress'
            for o in (False,True)
        ]
        prelude = f'import {NAME}\nimport Lean.Data.Json\n'
        patterns = [set(map(tuple,arcs)) for arcs in replay(prelude,lines,len(lines))]
        splices,layouts = [],{}
        stats = counted_ports(patterns,splices,layouts) | registered_profiles(patterns,layouts)
        stats['lean_splice_words'] = verify_splices(replay,prelude,splices)
        stats['lean_label_layouts'] = verify_labels(replay,prelude,layouts)
    report = dict(successful=True,replay=stats,memory=memory,peak_job_commit_bytes=peak_memory(),**metadata)
    (ROOT/RECEIPT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(stats,flush=True)


if __name__ == '__main__':
    main()
