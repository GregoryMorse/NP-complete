"""Rebuild the signed constraint proofs and replay the registered target witnesses."""

from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.classic import BinaryILP, signed_bits
from np.families.deletions import oracle_work
from np.families.linear import PseudoBoolean
from np.formal.check_csp_routes import accepted, normalize, render, world_count
from np.formal.check_numeric_ilp import strict_equal
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.dominating_set.verify import packet as base_packet, samples as base_samples
from np.research.graph_deletion.check_tight_cover import target_census
from np.research.graph_deletion.lean_replay import AXIOMS, FORBIDDEN
from np.research.graph_deletion.typed_routes import TARGETS
from np.research.graph_deletion.verify_fan import SAT_SOURCE, local_proof_closure
from np.research.lean_route_build import audited_library, build_local
from np.research.set_cover_ilp.verify import rows
from np.research.set_cover_ilp.verify_deletion_routes import PROBES as DELETION_PROBES
from np.routing import build_route, route_registry

from .routes import IMPORTS, NAMESPACE, PROBE_IMPORTS, PSEUDO_BOOLEAN, STEPS, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DELETION = ROOT / 'research/graph_deletion'
PUBLIC_PROOFS = (
    'PseudoBooleanBridge.toILP', 'PseudoBooleanBridge.fromILP', 'PseudoBooleanBridge.parameters',
    'PseudoBooleanBridge.expand_iff', 'PseudoBooleanBridge.field_minimum',
    'ClausalPseudoBoolean.sat', 'ClausalPseudoBoolean.three', 'ClausalPseudoBoolean.row_count',
    'ClausalPseudoBoolean.row_iff', 'ClausalPseudoBoolean.row_data',
)


def pb(n, rows, rhs, kinds):
    return PseudoBoolean(n, rows, kinds, rhs, signed_bits(a for row in rows for a in row), signed_bits(rhs))


ORDINARY = (
    pb(0, (), (), ()), pb(0, ((),), (1,), ('=',)), pb(1, ((1,),), (1,), ('=',)),
    pb(2, ((1,1),), (1,), ('=',)), pb(2, ((1,0),(1,1)), (1,1), ('>=','<=')),
)
DIRECT = ORDINARY + (
    pb(0, ((),()), (0,-2), ('>=','<=')),
    pb(3, ((1,1,1),), (1,), ('=',)),
    pb(2, ((-128,7),(0,-1),(0,0)), (-128,0,0), ('>=','=','<=')),
    pb(2, ((-(2**127),0),), (-(2**127),), ('=',)),
)


def samples(domain, direct=False):
    if domain == PSEUDO_BOOLEAN:
        return DIRECT if direct else ORDINARY
    if domain == 'binary-ilp' and direct:
        return (*base_samples(domain, False),BinaryILP(0, ((),), (-1,), 9, 17))
    return base_samples(domain,direct)


def packet(value):
    if isinstance(value, PseudoBoolean):
        return dict(n=value.nvars, matrix=[list(row) for row in value.matrix], rhs=list(value.rhs),
                    bits=[value.coefficient_bits,value.rhs_bits],relations=list(value.relations))
    return base_packet(value)


def expected(identifier, source, stages, direct=None):
    built = build_reduction(identifier,source) if direct else build_route(identifier,source)
    target = built.target
    assert target.size == built.predicted_size and count_factor(built) == 1
    if direct:
        predicted = evaluate_formula(formula_spec(direct),direct,source)
        assert predicted == predict_parameters(direct,source)
        assert all(target.parameters[key] == value for key,value in predicted.items())
    forward = rows(source,target,built.encode,built.decode)
    capacity = world_count(target)
    complete = capacity <= 256
    reverse = rows(target,source,built.decode,built.encode) if complete else []
    if complete:
        assert sorted([image,word,image] for word,image,_ in forward) == reverse
    return dict(route=identifier,source=packet(source),target=packet(target),factors=[1]*len(stages),
                source_worlds=world_count(source),target_worlds=capacity if complete else 0,
                complete=complete,forward=forward,reverse=reverse)


def check_ordinary(records, route_rows, data):
    entries = {entry['id']:entry for entry in data['implementations']}
    reference = [expected(r['id'],p,r['steps']) for r in route_rows for p in samples(r['source'])]
    direct = [expected(key,p,(key,),entries[key]) for key,(source,*_) in STEPS.items()
              for p in samples(source,True)]
    reference.extend(direct)
    observed = [normalize(row) for row in records]
    strict_equal(observed,reference)
    i = next(i for i,row in enumerate(observed) if row['route']=='C02' and row['forward'])
    forged = deepcopy(observed[i])
    forged['factors'][0] = 2
    try:
        strict_equal(forged,reference[i])
    except AssertionError:
        pass
    else:
        raise AssertionError('The replay accepted a non-unit factor for C02')
    return dict(profiles=len(reference), direct_profiles=len(direct), completed_targets=sum(r['complete'] for r in reference),
                forward_pairs=sum(len(row['forward']) for row in reference),rejected_corruptions=1)


def check_deletion(records, route_rows):
    complete = pairs = 0
    cases = [(r,p) for r in route_rows for p in samples(r['source'])]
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
            complete += 1
    return dict(profiles=len(cases),completed_targets=complete,forward_pairs=pairs)


def main():
    memory = limit_memory(1450)
    formal = ROOT / 'formal'
    pin = formal / 'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/','--').replace(':','---')
    local = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME',local if local.is_dir() else Path.home()/'.elan'))
    executable = elan/'toolchains'/release/'bin'/('lean.exe' if os.name == 'nt' else 'lean')
    research = ROOT/'research'
    closure = local_proof_closure((*IMPORTS,*PROBE_IMPORTS),(
        HERE,research/'set_cover_ilp',research/'dominating_set',DELETION,formal,formal/'vendor/palomar',
    ))
    files = [source for _,source in closure] + [pin,Path(__file__)]
    files += [ROOT / path for path in (
        'reductions.json','routes.json','reduction_formulas.json','registry.py','routing.py','formulas.py',
        'classic.py','classic_sizes.py','families/linear.py','transforms/constraints.py',
        'encodings/constraint_sizes.py','research/pseudo_boolean/routes.py','optimality/memory.py',
        'formal/check_numeric_routes.py','formal/check_numeric_ilp.py','formal/check_csp_routes.py',
        'research/dominating_set/verify.py','research/dominating_set/routes.py',
        'research/set_cover_ilp/deletion_routes.py','research/set_cover_ilp/verify_deletion_routes.py',
        'research/set_cover_ilp/routes.py','research/set_cover_ilp/verify.py',
        'research/graph_deletion/typed_routes.py','research/graph_deletion/verify_fan.py',
        'research/graph_deletion/lean_replay.py','research/graph_deletion/check_tight_cover.py',
        'research/lean_route_build.py','encodings/size_maps.py','transforms/ilp_cnf.py',
        'set_cover.py','set_sizes.py','transforms/deletions.py','transforms/domination.py',
    )] + list(formal.glob('generate_*.py'))

    def hashes():
        return {p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in files}

    before = hashes()
    cache = audited_library(ROOT,closure,before)
    assert cache, 'The checked Lean library is needed for the focused route replay.'
    data,catalogue = registry(),route_registry()
    source,(imports,ordinary_calls,deletion_calls),declared,ids = generate(data,catalogue)
    route_rows = selected(catalogue)
    names = [f'NPFormal.{name}' for name in PUBLIC_PROOFS]
    names.extend(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in declared
                 for suffix in ('','_factor','_witnesses'))
    assert not FORBIDDEN.search(source)
    with TemporaryDirectory(prefix='signed-constraint-',dir=ROOT/'tmp') as tmp:
        work = Path(tmp)
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(work,cache[0]))))

        def lean(cwd,*args):
            run = subprocess.run([str(executable),'-j','1','-s','8192',*args],cwd=cwd,
                                 env=env,encoding='utf-8',capture_output=True,timeout=180)
            if run.returncode:
                raise RuntimeError(run.stdout+run.stderr)
            return run.stdout

        build_local(lean,ROOT,work,closure)
        (work/f'{NAMESPACE}.lean').write_text(source,encoding='utf-8')
        lean(work,'-o',f'{NAMESPACE}.olean',f'{NAMESPACE}.lean')
        audit = f'import {NAMESPACE}\n'+''.join(f'#print axioms {name}\n' for name in names)
        (work/'Audit.lean').write_text(audit,encoding='utf-8')
        axioms = {name:sorted(t.strip() for t in items.split(',') if t.strip())
                  for name,items in AXIOMS.findall(lean(work,'Audit.lean'))}
        assert set(axioms)==set(names) and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in axioms.values())

        fixture = work/'PseudoBooleanRouteFixtures.lean'
        ordinary = []
        setup = [call for call in ordinary_calls if call.startswith('  let ')]
        calls = ordinary_calls[len(setup):]
        for begin in range(0,len(calls),4):
            print(f'Replaying constraint fixtures {begin+1} to {min(begin+4,len(calls))}',flush=True)
            fixture.write_text(imports+'set_option linter.unusedVariables false\ndef main : IO Unit := do\n'
                               +'\n'.join([*setup,*calls[begin:begin+4]])+'\n',encoding='utf-8')
            ordinary.extend(json.loads(row) for row in lean(work,'--run',fixture.name).splitlines())
        graph = []
        template = (f'import {NAMESPACE}\nimport PseudoBooleanProbes\nimport Lean.Data.Json\n'
                    + SAT_SOURCE + DELETION_PROBES.replace('NPFormal.RegisteredCoverageDeletion',f'NPFormal.{NAMESPACE}')
                    + '\ndef main : IO Unit := do\n')
        for call in deletion_calls:
            print('Replaying '+call.split('"')[1],flush=True)
            fixture.write_text(template+call+'\n',encoding='utf-8')
            graph.extend(json.loads(row) for row in lean(work,'--run',fixture.name).splitlines())
        checks = dict(ordinary=check_ordinary(ordinary,[r for r in route_rows if r['target'] not in TARGETS],data),
                      graph_deletion=check_deletion(graph,[r for r in route_rows if r['target'] in TARGETS]))
    assert before == hashes() and audited_library(ROOT,closure,before)
    report = dict(successful=True,toolchain=version,audited_declarations=axioms,routes=ids,
                  route_steps={r['id']:r['steps'] for r in route_rows},replay=checks,
                  sha256=before,memory=memory,peak_job_commit_bytes=peak_memory())
    output = ROOT/'results/pseudo-boolean-routes-lean.json'
    output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(checks,flush=True)


if __name__ == '__main__':
    main()
