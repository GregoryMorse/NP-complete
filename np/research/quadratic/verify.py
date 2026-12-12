"""Rebuild the QUBO bridge, audit its proofs and replay the registered exact routes."""

from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.classic import signed_bits
from np.families.deletions import oracle_work
from np.families.quadratic import QUBO
from np.formal.check_csp_routes import accepted, normalize, render, world_count
from np.formal.check_numeric_ilp import strict_equal
from np.formulas import evaluate_formula, formula_spec, predict_parameters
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

from .compact import compact_ilp
from .routes import IMPORTS, NAMESPACE, PRIMITIVE, PROBE_IMPORTS, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SCOPE_PROOFS = (
    'NPFormal.ProductRows.correct', 'NPFormal.ProductRows.unit_metrics',
    'NPFormal.ProductRows.compact_metrics', 'NPFormal.ProductRows.frontier',
    'NPFormal.QuadraticBridge.compactReduction',
    'NPFormal.QuadraticBridge.independent_layout_frontier',
)
BRIDGE_PROOFS = (
    'NPFormal.QuadraticBridge.reduction', 'NPFormal.QuadraticBridge.rows_iff',
    'NPFormal.QuadraticBridge.parameters',
)


def quadratic(linear, pairs, constant, budget):
    a = signed_bits((*linear, *(term[2] for term in pairs)))
    return QUBO(len(linear), linear, pairs, constant, budget, a,
                signed_bits((constant,)), signed_bits((budget,)))


ORDINARY = (quadratic((), (), 0, 0), quadratic((), (), 0, -1),
            quadratic((0,0), ((0,1,1),), 0, 0))
EXPANDED = ORDINARY + (
    quadratic((-1,), (), 1, 0), quadratic((-1,0), ((0,1,2),), 0, 0),
    quadratic((0,0), ((0,1,-1),), 0, 4),
    quadratic((0,0,0), ((0,1,1),(1,2,-1)), 0, 0),
    quadratic((), (), 2**127, -(2**127)),
)


def packet(value):
    if isinstance(value, QUBO):
        return dict(n=value.nvars, linear=list(value.linear), quadratic=list(map(list,value.quadratic)),
                    constant=value.constant, budget=value.budget)
    return base_packet(value)


def extend(source, w):
    return w + tuple(w[i] and w[j] for i,j,_ in source.quadratic)


def dimensions(source, two):
    n = source.nvars + len(source.quadratic)
    q = len(source.quadratic)
    m = (2 if two else 3)*q+1
    a = max(signed_bits(source.linear + tuple(value for _,_,value in source.quadratic)),
            (3 if two else 2) if q else 1)
    b = max(signed_bits((source.budget-source.constant,)), 2 if q else 1)
    return dict(n=n, m=m, nnz=(7 if two else 8)*q+sum(v != 0 for v in source.linear),
                b_A=a, b_rhs=b, integer_payload_bits=m*(n*a+b))


def expected(identifier, source, stages, direct=None):
    if identifier == 'compact':
        target = compact_ilp(source)
        encode = lambda w: extend(source,w)
        decode = lambda w: w[:source.nvars]
    else:
        built = build_reduction(identifier,source) if direct is not None else build_route(identifier,source)
        target, encode, decode = built.target,built.encode,built.decode
        assert target.size == built.predicted_size and count_factor(built) == 1
    if direct is not None:
        predicted = evaluate_formula(formula_spec(direct),direct,source)
        assert predicted == predict_parameters(direct,source)
        assert all(target.parameters[key] == value for key,value in predicted.items())
    if direct is not None or identifier == 'compact':
        assert all(target.parameters[key] == value for key,value in dimensions(source,identifier=='compact').items())
    forward = rows(source,target,encode,decode)
    capacity = world_count(target)
    complete = capacity <= 256
    reverse = rows(target,source,decode,encode) if complete else []
    if complete:
        assert sorted([image,word,image] for word,image,_ in forward) == reverse
    return dict(route=identifier,source=packet(source),target=packet(target),factors=[1]*len(stages),
                source_worlds=world_count(source),target_worlds=capacity if complete else 0,
                complete=complete,forward=forward,reverse=reverse)


def replay_graph(records, route_rows):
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


def exhaustive():
    cases = [
        quadratic((a,b), ((0,1,c),), shift, bound)
        for a,b,c,shift,bound in product(range(-2,3),range(-2,3),range(-2,3),range(-1,2),range(-2,3))
    ]
    # Reversed pairs cancel and the diagonal folds into the single linear term.
    cases += [QUBO(2, (0,0), ((1,0,1),(0,1,-1),(0,0,1)), -1, 0, 3, 2, 1)]
    cheaper = same = larger = pairs = 0
    for source in cases:
        unit = build_reduction(PRIMITIVE,source).target
        compact = compact_ilp(source)
        expected_images = {extend(source,w) for w in accepted(source)}
        assert expected_images == set(accepted(unit)) == set(accepted(compact))
        pairs += len(expected_images)
        for target,two in ((unit,False),(compact,True)):
            assert all(target.parameters[key] == val for key,val in dimensions(source,two).items())
        n,a,b = (unit.parameters[k] for k in ('n','b_A','b_rhs'))
        q = len(source.quadratic)
        delta = compact.parameters['integer_payload_bits']-unit.parameters['integer_payload_bits']
        if q and a == 2:
            assert delta == n-q*b
        else:
            assert delta == -q*(n*a+b)
        cheaper += delta < 0
        same += delta == 0
        larger += delta > 0
    assert min(cheaper,same,larger) > 0
    return dict(profiles=len(cases),completed_targets=len(cases),forward_pairs=pairs,
                compact_cheaper=cheaper,equal_payload=same,compact_larger=larger)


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
    closure = local_proof_closure((*IMPORTS,*PROBE_IMPORTS,'ProductLayoutOptimality'),(
        HERE,research/'pseudo_boolean',research/'set_cover_ilp',research/'dominating_set',
        research/'graph_deletion',formal,formal/'vendor/palomar',
    ))
    inherited = ROOT/'results/pseudo-boolean-routes-lean.json'
    files = {path for _,path in closure} | {pin, inherited, Path(__file__), HERE/'routes.py', HERE/'compact.py'}
    files.update(ROOT/path for path in json.loads(inherited.read_text(encoding='utf-8'))['sha256'])
    files.add(ROOT/'families/quadratic.py')

    def hashes():
        return {p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in sorted(files)}

    before = hashes()
    cache = audited_library(ROOT,closure,before)
    assert cache, 'The checked Lean library is needed for the focused quadratic replay.'
    data,catalogue = registry(),route_registry()
    module,(imports,ordinary_calls,graph_calls),declarations,ids = generate(data,catalogue)
    route_rows = selected(catalogue)
    names = [*SCOPE_PROOFS,*BRIDGE_PROOFS,
             *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in declarations
               for suffix in ('','_factor','_witnesses'))]
    assert not FORBIDDEN.search(module)
    with TemporaryDirectory(prefix='quadratic-',dir=ROOT/'tmp') as tmp:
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
        audit = f'import {NAMESPACE}\nimport ProductLayoutOptimality\n'+''.join(f'#print axioms {name}\n' for name in names)
        (work/'Audit.lean').write_text(audit,encoding='utf-8')
        axioms = {name:sorted(t.strip() for t in items.split(',') if t.strip())
                  for name,items in AXIOMS.findall(lean(work,'Audit.lean'))}
        assert set(axioms)==set(names) and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in axioms.values())

        fixture = work/'QuadraticFixtures.lean'
        ordinary, graph = [], []
        graph_prelude = (f'import {NAMESPACE}\nimport QuadraticProbes\nimport Lean.Data.Json\n'
                         + SAT_SOURCE + DELETION_PROBES.replace('NPFormal.RegisteredCoverageDeletion',
                                                                 f'NPFormal.{NAMESPACE}'))
        for prelude,calls,records,batch in ((imports,ordinary_calls,ordinary,4),(graph_prelude,graph_calls,graph,1)):
            for begin in range(0,len(calls),batch):
                group = calls[begin:begin+batch]
                print('Replaying '+', '.join(call.split('"')[1] for call in group),flush=True)
                fixture.write_text(prelude+'\nset_option linter.unusedVariables false\ndef main : IO Unit := do\n'
                                   +'\n'.join(group)+'\n',encoding='utf-8')
                records.extend(json.loads(row) for row in lean(work,'--run',fixture.name).splitlines())
        ordinary_rows = [r for r in route_rows if r['target'] not in TARGETS]
        reference = [expected(r['id'],p,r['steps']) for r in ordinary_rows for p in ORDINARY]
        primitive = next(entry for entry in data['implementations'] if entry['id']==PRIMITIVE)
        reference.extend(expected(PRIMITIVE,p,[PRIMITIVE],primitive) for p in EXPANDED)
        reference.extend(expected('compact',p,['compact']) for p in EXPANDED)
        for observed,model in zip(ordinary,reference,strict=True):
            try:
                strict_equal(normalize(observed),model)
            except AssertionError as mismatch:
                different = [key for key in model if observed.get(key) != model[key]]
                raise AssertionError(f"Replay mismatch on {model['route']} with {model['source']}: "
                                     f"{different}") from mismatch
        checks = dict(ordinary=dict(profiles=len(reference),direct_profiles=2*len(EXPANDED),
                                   completed_targets=sum(r['complete'] for r in reference),
                                   forward_pairs=sum(len(r['forward']) for r in reference)),
                      graph_deletion=replay_graph(graph,[r for r in route_rows if r['target'] in TARGETS]),
                      exhaustive=exhaustive())
    assert before == hashes() and audited_library(ROOT,closure,before)
    report = dict(successful=True,toolchain=version,audited_declarations=axioms,routes=ids,
                  route_steps={r['id']:r['steps'] for r in route_rows},replay=checks,
                  sha256=before,memory=memory,peak_job_commit_bytes=peak_memory())
    output = ROOT/'results/quadratic-routes-lean.json'
    output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(checks,flush=True)


if __name__ == '__main__':
    main()
