"""Rebuild the direct MaxSAT proofs and replay the registered exact routes."""

from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.families.cuts import MaxCut
from np.families.maxsat import MaxSAT, WeightedMaxSAT
from np.families.quadratic import QUBO
from np.formal.check_csp_routes import accepted, normalize, world_count
from np.formal.check_numeric_ilp import strict_equal
from np.formal.check_numeric_routes import data as numeric_data
from np.formulas import evaluate_formula, formula_spec, predict_parameters
from np.model import CNF
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor
from np.registry import build_reduction, registry
from np.research.cuts import verify as cuts
from np.research.graph_deletion.lean_replay import AXIOMS, FORBIDDEN
from np.research.graph_deletion.verify_fan import local_proof_closure
from np.research.lean_route_build import audited_library, build_local
from np.research.pseudo_boolean import verify as pseudo_boolean
from np.research.quadratic import verify as quadratic
from np.research.set_cover_ilp.verify import rows
from np.routing import build_route, route_registry
from np.transforms.maxsat import sat_to_maxsat

from .multiplicity import multiplicity_threshold
from .routes import IMPORTS, NAMESPACE, PROBE_IMPORTS, STEPS, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGES = (
    'NPFormal.MaxSatBridge.sat', 'NPFormal.MaxSatBridge.three', 'NPFormal.MaxSatBridge.weightedSat',
    'NPFormal.MaxSatBridge.weightedThree', 'NPFormal.MaxSatBridge.unweighted_iff',
    'NPFormal.MaxSatBridge.weighted_iff', 'NPFormal.MaxSatBridge.unweighted_parameters',
    'NPFormal.MaxSatBridge.weighted_parameters',
)
BOUNDS = (
    'NPFormal.MaxSatBridge.unweighted_fixed_tape_minimum',
    'NPFormal.MaxSatBridge.weighted_fixed_tape_minimum',
    'NPFormal.MaxSatMultiplicity.reduction', 'NPFormal.MaxSatMultiplicity.correct',
    'NPFormal.MaxSatMultiplicity.field_dominance', 'NPFormal.MaxSatMultiplicity.attained_minimum',
)

COMPACT = (CNF(0,()), CNF(0,((),)), CNF(2,((1,),(1,))),
           CNF(1,((1,),(1,),(-1,),(-1,))))


def samples(domain, direct=False):
    if domain == 'max-cut':
        return cuts.ORDINARY
    if domain == 'qubo-threshold':
        return quadratic.ORDINARY
    return pseudo_boolean.samples(domain,direct)


def packet(value):
    if isinstance(value,MaxSAT):
        return dict(cnf=numeric_data(value.cnf),q=value.threshold,b_q=value.parameters['b_q'])
    if isinstance(value,WeightedMaxSAT):
        fields = {k:value.parameters[k] for k in ('B','b_w','b_B','m_h','m_s','integer_payload_bits')}
        return fields | dict(cnf=numeric_data(value.cnf),weights=list(value.weights),hard=list(value.hard))
    if isinstance(value,MaxCut):
        return cuts.packet(value)
    if isinstance(value,QUBO):
        return quadratic.packet(value)
    return pseudo_boolean.packet(value)


def expected(identifier, source, stages, direct=None):
    if identifier == 'maxsat-multiplicity':
        target = multiplicity_threshold(source)
        encode = decode = tuple
    elif direct is not None:
        built = build_reduction(identifier,source)
        target, encode, decode = built.target,built.encode,built.decode
        assert target.size == built.predicted_size and count_factor(built)==1
        fields = evaluate_formula(formula_spec(direct),direct,source)
        assert fields == predict_parameters(direct,source) == target.parameters
        assert target.cnf == source
    else:
        built = build_route(identifier,source)
        target, encode, decode = built.target,built.encode,built.decode
        assert target.size == built.predicted_size and count_factor(built)==1
    forward = rows(source,target,encode,decode)
    capacity = world_count(target)
    complete = capacity <= 256
    reverse = rows(target,source,decode,encode) if complete else []
    if complete:
        assert sorted([image,word,image] for word,image,_ in forward) == reverse
    return dict(route=identifier,source=packet(source),target=packet(target),factors=[1]*len(stages),
                source_worlds=world_count(source),target_worlds=capacity if complete else 0,
                complete=complete,forward=forward,reverse=reverse)


def exhaustive():
    cases = []
    on_one_var = ((),(1,),(-1,),(1,1),(1,-1))
    for m in range(5):
        cases.extend(CNF(1,tape,width_bound=3) for tape in product(on_one_var,repeat=m))
    full_rows = tuple(product((1,-1),(2,-2),(3,-3)))
    for mask in range(1 << len(full_rows)):
        cases.append(CNF(3,tuple(c for i,c in enumerate(full_rows) if mask & (1 << i)),width_bound=3))
    cases.extend((*COMPACT,CNF(4,(),width_bound=8)))

    checks = dict(profiles=len(cases),source_words=0,accepted_words=0,smaller_thresholds=0,
                  smaller_threshold_fields=0,attains_pointwise_cutoff=0,zero_counts=0)
    for source in cases:
        legacy = sat_to_maxsat(source).target
        weighted = sat_to_maxsat(source,weighted=True).target
        compact = multiplicity_threshold(source)
        # CNF equality includes the declared width, which the Lean semantic CNF does not store.
        assert all(t.cnf == source for t in (legacy,weighted,compact))
        accepted_words = set(accepted(source))
        checks['accepted_words'] += len(accepted_words)
        checks['source_words'] += world_count(source)
        checks['zero_counts'] += not accepted_words
        assert accepted_words==set(accepted(legacy))==set(accepted(weighted))==set(accepted(compact))
        assert 0<=compact.threshold<=legacy.threshold
        assert compact.parameters['b_q']<=legacy.parameters['b_q']
        rejected_scores = [
            sum(any(w[abs(x)-1] == (x>0) for x in row) for row in source.clauses)
            for w in product((False,True),repeat=source.nvars) if w not in accepted_words
        ]
        minimum_cutoff = max(rejected_scores,default=-1)+1
        assert compact.threshold>=minimum_cutoff
        checks['attains_pointwise_cutoff'] += compact.threshold==minimum_cutoff
        checks['smaller_thresholds'] += compact.threshold<legacy.threshold
        checks['smaller_threshold_fields'] += compact.parameters['b_q']<legacy.parameters['b_q']
    assert checks['smaller_threshold_fields']>0 and checks['attains_pointwise_cutoff']<len(cases)
    return checks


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
    closure = local_proof_closure((*IMPORTS,*PROBE_IMPORTS),(
        HERE,research/'cuts',research/'quadratic',research/'pseudo_boolean',research/'set_cover_ilp',
        research/'dominating_set',research/'graph_deletion',formal,formal/'vendor/palomar',
    ))
    files = {path for _,path in closure} | {pin,Path(__file__),HERE/'routes.py',HERE/'multiplicity.py'}
    files.update(ROOT/path for path in ('transforms/maxsat.py','families/maxsat.py','model.py'))
    inherited = {}
    for name in ('cut-routes-lean.json','quadratic-routes-lean.json'):
        prior = ROOT/'results'/name
        report = json.loads(prior.read_text(encoding='utf-8'))
        assert report['successful'] and report['sha256']
        files.add(prior)
        files.update(ROOT/path for path in report['sha256'])
        for path,digest in report['sha256'].items():
            assert inherited.setdefault(path,digest)==digest, path
    files.update(ROOT/path for path in ('research/cuts/routes.py','research/cuts/verify.py',
                                        'research/quadratic/routes.py','research/quadratic/verify.py'))

    def hashes():
        return {p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in sorted(files)}

    before = hashes()
    assert all(before[path]==old for path,old in inherited.items()), 'Stale inherited constraint evidence'
    cache = audited_library(ROOT,closure,before)
    assert cache, 'The checked Lean library is needed for the MaxSAT replay.'
    data,catalogue = registry(),route_registry()
    module,(imports,setup,calls),declarations,ids = generate(data,catalogue)
    route_rows = selected(catalogue)
    names = [*BRIDGES,*BOUNDS,
             *(f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in declarations
               for suffix in ('','_factor','_witnesses'))]
    assert not FORBIDDEN.search(module)
    with TemporaryDirectory(prefix='maxsat-',dir=ROOT/'tmp') as tmp:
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
        audit = f'import {NAMESPACE}\nimport MaxSatMultiplicity\n'+''.join(f'#print axioms {name}\n' for name in names)
        (work/'Audit.lean').write_text(audit,encoding='utf-8')
        axioms = {name:sorted(t.strip() for t in items.split(',') if t.strip())
                  for name,items in AXIOMS.findall(lean(work,'Audit.lean'))}
        assert set(axioms)==set(names) and all(set(a)<={'propext','Classical.choice','Quot.sound'}
                                              for a in axioms.values())

        fixture = work/'MaxSatFixtures.lean'
        observed = []
        for begin in range(0,len(calls),4):
            group = calls[begin:begin+4]
            print('Replaying '+', '.join(call.split('"')[1] for call in group),flush=True)
            fixture.write_text(imports+'\nset_option linter.unusedVariables false\ndef main : IO Unit := do\n'
                               +'\n'.join([*setup,*group])+'\n',encoding='utf-8')
            observed.extend(json.loads(row) for row in lean(work,'--run',fixture.name).splitlines())
        reference = [expected(r['id'],p,r['steps']) for r in route_rows for p in samples(r['source'])]
        entries = {entry['id']:entry for entry in data['implementations']}
        direct = [expected(k,p,[k],entries[k]) for k,(source,*_) in STEPS.items() for p in samples(source,True)]
        compact = [expected('maxsat-multiplicity',p,('maxsat-multiplicity',)) for p in COMPACT]
        reference.extend([*direct,*compact])
        for row,model in zip(observed,reference,strict=True):
            try:
                strict_equal(normalize(row),model)
            except AssertionError as mismatch:
                different = [key for key in model if row.get(key) != model[key]]
                raise AssertionError(f"Replay mismatch on {model['route']} with {model['source']}: "
                                     f"{different}") from mismatch
        checks = dict(profiles=len(reference),direct_profiles=len(direct),compact_profiles=len(compact),
                      completed_targets=sum(r['complete'] for r in reference),
                      forward_pairs=sum(len(r['forward']) for r in reference),exhaustive=exhaustive())
    assert before == hashes() and audited_library(ROOT,closure,before)
    report = dict(successful=True,toolchain=version,audited_declarations=axioms,routes=ids,
                  route_steps={r['id']:r['steps'] for r in route_rows},replay=checks,
                  sha256=before,memory=memory,peak_job_commit_bytes=peak_memory())
    output = ROOT/'results/maxsat-routes-lean.json'
    output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(checks,flush=True)


if __name__ == '__main__':
    main()
