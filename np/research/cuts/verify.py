"""Audit the cut encodings in Lean and compare their finite labeled witnesses."""

from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.classic import signed_bits
from np.families.cuts import MaxCut
from np.families.deletions import oracle_work
from np.formal.check_csp_routes import accepted, normalize, render, world_count
from np.formal.check_numeric_ilp import strict_equal
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.graphs import Graph
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.graph_deletion.check_tight_cover import target_census
from np.research.graph_deletion.lean_replay import AXIOMS, FORBIDDEN
from np.research.graph_deletion.typed_routes import TARGETS
from np.research.graph_deletion.verify_fan import SAT_SOURCE, local_proof_closure
from np.research.lean_route_build import audited_library, build_local
from np.research.pseudo_boolean.verify import packet as base_packet
from np.research.set_cover_ilp.verify import rows
from np.research.set_cover_ilp.verify_deletion_routes import PROBES as DELETION_PROBES
from np.routing import build_route, route_registry

from .decision import decision_ilp
from .routes import IMPORTS, NAMESPACE, PRIMITIVE, PROBE_IMPORTS, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGE_PROOFS = (
    'NPFormal.CutBridge.reduction', 'NPFormal.CutBridge.exact_iff', 'NPFormal.CutBridge.parameters',
)
BOUND_PROOFS = (
    'NPFormal.CutRows.correct', 'NPFormal.CutRows.sound', 'NPFormal.CutRows.minimum',
    'NPFormal.CutBridge.independent_minimum', 'NPFormal.CutBridge.decision_iff',
    'NPFormal.CutBridge.zero_side_fiber',
)


def cut(n, edges, threshold):
    return MaxCut(Graph(n,edges,False),threshold)


EDGE = ((0,1),)
ORDINARY = (cut(0,(),0),cut(0,(),1),cut(2,EDGE,0))
DIRECT = ORDINARY + (
    cut(2,EDGE,1),cut(2,EDGE,2),cut(1,(),0),cut(3,((0,1),(1,2)),1),
    cut(3,((0,1),(0,2),(1,2)),2),cut(0,(),-(2**127)),cut(0,(),2**127),
)


def packet(value):
    if isinstance(value,MaxCut):
        return dict(n=value.graph.nvertices,edges=list(map(list,value.graph.edges)),
                    threshold=value.threshold)
    return base_packet(value)


def extend(source, w):
    return w + tuple(w[i] != w[j] for i,j in source.graph.edges)


def sizes(source, exact):
    n = source.graph.nvertices
    e = len(source.graph.edges)
    m = (4 if exact else 2)*e+int(n>0)+1
    a = 2 if n else 1
    b = max(signed_bits((-source.threshold,)),3 if e else 1)
    return dict(n=n+e, m=m, nnz=(13 if exact else 7)*e+int(n>0), b_A=a, b_rhs=b,
                integer_payload_bits=m*((n+e)*a+b))


def expected(identifier, source, steps, direct=None):
    built = build_reduction(identifier,source) if direct is not None else build_route(identifier,source)
    target = built.target
    assert target.size == built.predicted_size and count_factor(built)==1
    if direct is not None:
        predicted = evaluate_formula(formula_spec(direct),direct,source)
        assert predicted == predict_parameters(direct,source)
        assert all(target.parameters[key] == value for key,value in predicted.items())
        assert all(target.parameters[key] == value for key,value in sizes(source,True).items())
    forward = rows(source,target,built.encode,built.decode)
    capacity = world_count(target)
    complete = capacity <= 256
    reverse = rows(target,source,built.decode,built.encode) if complete else []
    if complete:
        assert sorted([image,word,image] for word,image,_ in forward) == reverse
    return dict(route=identifier,source=packet(source),target=packet(target),factors=[1]*len(steps),
                source_worlds=world_count(source),target_worlds=capacity if complete else 0,
                complete=complete,forward=forward,reverse=reverse)


def compare_graph(records, route_rows):
    completed = pairs = 0
    cases = [(route,source) for route in route_rows for source in ORDINARY]
    for row,(route,source) in zip(records,cases,strict=True):
        assert row['route'] == route['id'] and row['source'] == packet(source)
        built = build_route(route['id'],source)
        target = built.target
        assert target.size == built.predicted_size and count_factor(built) == 1
        assert row['factors'] == [1]*len(route['steps']) and row['bound'] == target.threshold
        (orders,), undirected, directed = row['shape']
        edges = [tuple(edge) for edge in (directed if target.arcs else undirected)]
        assert orders[int(target.arcs)] == target.graph.nvertices and tuple(sorted(edges)) == target.graph.edges
        order = {edge:i for i,edge in enumerate(edges)}
        slots = [order[e] for e in target.graph.edges] if target.arcs else list(range(target.slots))
        words = {render(source,word):word for word in accepted(source)}
        assert len(row['forward']) == len(words) and {code for code,_,_ in row['forward']} == set(words)
        images = set()
        for code, bitmap, restored in row['forward']:
            word = words[code]
            assert code == restored and len(bitmap) == target.slots and all(type(bit) is bool for bit in bitmap)
            image = tuple(bitmap[i] for i in slots)
            assert built.encode(word) == image and built.decode(image) == word
            images.add(image)
        assert len(images) == len(words)
        pairs += len(images)
        if oracle_work(target,40_000) <= 40_000:
            assert images == target_census(target,independent=True)
            completed += 1
    return dict(profiles=len(cases),completed_targets=completed,forward_pairs=pairs)


def compare_decision(records):
    pairs = 0
    for source,row in zip(DIRECT,records,strict=True):
        target = decision_ilp(source)
        assert all(target.parameters[key] == value for key,value in sizes(source,False).items())
        project = lambda w: w[:source.graph.nvertices]
        forward = sorted([render(source,w),render(target,extend(source,w))] for w in accepted(source))
        reverse = sorted([render(target,w),render(source,project(w))] for w in accepted(target))
        assert {a for a,_ in forward} == {b for _,b in reverse}
        strict_equal(dict(row,forward=sorted(row['forward']),backward=sorted(row['backward'])),
                     dict(source=packet(source),target=packet(target),forward=forward,backward=reverse))
        pairs += len(reverse)
    return dict(profiles=len(DIRECT),completed_targets=len(DIRECT),target_witnesses=pairs)


def exhaustive():
    cases = bigger = noninteger = varying = equal = 0
    for n in range(5):
        possible = tuple(combinations(range(n),2))
        for mask in range(1 << len(possible)):
            edges = tuple(e for i,e in enumerate(possible) if mask & (1 << i))
            for k in range(-1,len(edges)+2):
                source = cut(n,edges,k)
                exact = build_reduction(PRIMITIVE,source)
                relaxed = decision_ilp(source)
                source_words = set(accepted(source))
                exact_words = set(accepted(exact.target))
                decision_words = set(accepted(relaxed))
                assert count_factor(exact) == 1
                assert {exact.encode(w) for w in source_words} == exact_words
                assert {exact.decode(w) for w in exact_words} == source_words
                assert {w[:n] for w in decision_words} == source_words
                assert exact_words <= decision_words
                for target,full in ((exact.target,True),(relaxed,False)):
                    assert all(target.parameters[key] == value for key,value in sizes(source,full).items())
                cases += 1
                bigger += len(decision_words)>len(exact_words)
                equal += len(decision_words)==len(exact_words)
                noninteger += bool(exact_words and len(decision_words)%len(exact_words))
                varying += len(set(Counter(w[:n] for w in decision_words).values()))>1
    one_edge = ORDINARY[-1]
    example = [len(list(accepted(p))) for p in (one_edge, build_reduction(PRIMITIVE,one_edge).target,
                                              decision_ilp(one_edge))]
    assert example == [2,2,3] and noninteger and varying and bigger and equal
    return dict(profiles=cases, equal_counts=equal, larger_decision_counts=bigger,
                noninteger_factors=noninteger, nonuniform_fibers=varying, one_edge_example=example)


def main():
    memory = limit_memory(1450)
    formal = ROOT/'formal'
    pin = formal/'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/','--').replace(':','---')
    local = formal/'.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME',local if local.is_dir() else Path.home()/'.elan'))
    executable = elan/'toolchains'/release/'bin'/('lean.exe' if os.name == 'nt' else 'lean')
    research = ROOT/'research'
    closure = local_proof_closure((*IMPORTS,*PROBE_IMPORTS,'IndependentCut'),(
        HERE,research/'quadratic',research/'pseudo_boolean',research/'set_cover_ilp',
        research/'dominating_set',research/'graph_deletion',formal,formal/'vendor/palomar',
    ))
    inherited = ROOT/'results/pseudo-boolean-routes-lean.json'
    files = {path for _,path in closure} | {pin,inherited,Path(__file__),HERE/'routes.py',HERE/'decision.py'}
    files.update(ROOT/path for path in json.loads(inherited.read_text(encoding='utf-8'))['sha256'])
    files.update(ROOT/path for path in ('transforms/cuts.py','families/cuts.py','graphs.py','families/models.py'))

    def hashes():
        return {p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in sorted(files)}

    before = hashes()
    cache = audited_library(ROOT,closure,before)
    assert cache, 'The checked Lean library is needed for the cut replay.'
    data,catalogue = registry(),route_registry()
    module,(imports,ordinary_calls,graph_calls),declarations,ids = generate(data,catalogue)
    route_rows = selected(catalogue)
    names = [*BRIDGE_PROOFS,*BOUND_PROOFS,
             *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in declarations
               for suffix in ('','_factor','_witnesses'))]
    assert not FORBIDDEN.search(module)
    with TemporaryDirectory(prefix='cut-ilp-',dir=ROOT/'tmp') as tmp:
        work = Path(tmp)
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(work,cache[0]))))

        def lean(cwd,*args):
            run = subprocess.run([str(executable),'-j','1','-s','8192',*args],cwd=cwd,
                                 env=env,encoding='utf-8',capture_output=True,timeout=180)
            if run.returncode:
                raise RuntimeError(run.stdout+run.stderr)
            return run.stdout

        build_local(lean,ROOT,work,closure)
        (work/f'{NAMESPACE}.lean').write_text(module,encoding='utf-8')
        lean(work,'-o',f'{NAMESPACE}.olean',f'{NAMESPACE}.lean')
        audit = f'import {NAMESPACE}\nimport IndependentCut\n'+''.join(f'#print axioms {name}\n' for name in names)
        (work/'Audit.lean').write_text(audit,encoding='utf-8')
        axioms = {name:sorted(t.strip() for t in items.split(',') if t.strip())
                  for name,items in AXIOMS.findall(lean(work,'Audit.lean'))}
        assert set(axioms)==set(names) and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in axioms.values())

        def replay(prelude, calls, batch):
            fixture = work/'CutFixtures.lean'
            records = []
            for begin in range(0,len(calls),batch):
                group = calls[begin:begin+batch]
                print('Replaying '+', '.join(call.split('"')[1] if '"' in call else call.strip()
                                           for call in group),flush=True)
                fixture.write_text(prelude+'\nset_option linter.unusedVariables false\ndef main : IO Unit := do\n'
                                   +'\n'.join(group)+'\n',encoding='utf-8')
                records.extend(json.loads(row) for row in lean(work,'--run',fixture.name).splitlines())
            return records

        graph_prelude = (f'import {NAMESPACE}\nimport CutProbes\nimport Lean.Data.Json\n'
                         + SAT_SOURCE + DELETION_PROBES.replace('NPFormal.RegisteredCoverageDeletion',
                                                                 f'NPFormal.{NAMESPACE}'))
        observed = replay(imports,ordinary_calls,4)
        graph = replay(graph_prelude,graph_calls,1)
        decision = replay('import CutProbes\n',['  NPFormal.CutProbes.decisionProbes'],1)
        ordinary_rows = [r for r in route_rows if r['target'] not in TARGETS]
        reference = [expected(r['id'],p,r['steps']) for r in ordinary_rows for p in ORDINARY]
        primitive = next(entry for entry in data['implementations'] if entry['id']==PRIMITIVE)
        reference.extend(expected(PRIMITIVE,p,[PRIMITIVE],primitive) for p in DIRECT)
        for row,model in zip(observed,reference,strict=True):
            try:
                strict_equal(normalize(row),model)
            except AssertionError as mismatch:
                different = [key for key in model if row.get(key) != model[key]]
                raise AssertionError(f"Replay mismatch on {model['route']} with {model['source']}: "
                                     f"{different}") from mismatch
        checks = dict(ordinary=dict(profiles=len(reference),direct_profiles=len(DIRECT),
                                   completed_targets=sum(r['complete'] for r in reference),
                                   forward_pairs=sum(len(r['forward']) for r in reference)),
                      graph_deletion=compare_graph(graph,[r for r in route_rows if r['target'] in TARGETS]),
                      decision=compare_decision(decision),exhaustive=exhaustive())
    assert before == hashes() and audited_library(ROOT,closure,before)
    report = dict(successful=True,toolchain=version,audited_declarations=axioms,routes=ids,
                  route_steps={r['id']:r['steps'] for r in route_rows},replay=checks,
                  sha256=before,memory=memory,peak_job_commit_bytes=peak_memory())
    output = ROOT/'results/cut-routes-lean.json'
    output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(checks,flush=True)


if __name__ == '__main__':
    main()
