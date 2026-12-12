"""Replay the guarded uniform prefix through every reviewed exact ILP suffix."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.families.deletions import oracle_work
from np.formal.check_csp_routes import accepted, normalize, render, world_count
from np.formal.check_numeric_ilp import strict_equal
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.registry import registry
from np.research.graph_deletion.check_tight_cover import target_census
from np.research.graph_deletion.lean_replay import AXIOMS, FORBIDDEN
from np.research.graph_deletion.typed_routes import TARGETS
from np.research.graph_deletion.verify_fan import SAT_SOURCE, local_proof_closure
from np.research.lean_route_build import audited_library, build_local
from np.research.set_cover_ilp.verify_deletion_routes import PROBES as DELETION_PROBES
from np.routing import build_route, route_registry

from .division_routes import IMPORTS, NAMESPACE, PROBE_IMPORTS, _assemble, generate
from .verify import cut, packet


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SAMPLES = (
    cut(3, ((0,1),(0,2),(1,2)), 1),
    cut(4, ((1,2),(1,3),(2,3)), 1),
)

GRAPH_PROBE = r"""
def guardedCoverageProbe {Q : Problem} (id : String) (route : Route CutDivision.guardedProblem Q)
    (coding : ∀ p, WitnessEquiv (Solutions Q (evaluate route p))
      (Solutions CutDivision.guardedProblem p × Fin (CutDivision.reduction.factor p)))
    (target : TargetView Q) : IO Unit := do
  for p in OddCliqueRouteProbes.samples do
    let q := evaluate route p
    let graph := target.graph q
    let src := OddCliqueRouteProbes.source
    IO.println (Json.mkObj [
      ("route",toJson id),("source",src.data p),("factors",toJson (factorTrace route p)),
      ("bound",toJson graph.budget),("shape",toJson (graphShapes graph.graph)),
      ("forward",toJson (OddCliqueRouteProbes.collect p (coding p) (fun z => toJson (target.word q z))))
    ]).compress
"""


def forward_pairs(built, words):
    images = {}
    source, target = built.source, built.target
    for side in words:
        for tag in range(count_factor(built)):
            image = encode_with_tag(built,side,tag)
            restored,rank = decode_with_tag(built,image)
            assert (restored,rank)==(side,tag) and image not in images
            assert built.decode(image)==side
            images[image] = [render(source,side),tag,render(target,image),render(source,restored),rank]
    assert recover_count(built,len(images))==len(words)
    return images


def ordinary_profile(record, built, images):
    source, target = built.source, built.target
    capacity = world_count(target)
    complete = capacity<=256
    reverse = []
    if complete:
        census = set(accepted(target))
        assert census==images.keys()
        for word in census:
            side,tag = decode_with_tag(built,word)
            restored = encode_with_tag(built,side,tag)
            assert restored==word
            reverse.append([render(target,word),render(source,side),tag,render(target,restored)])
    return dict(route=record['id'],source=packet(source),target=packet(target),factors=built.metadata['factor_trace'],
                source_worlds=world_count(source),target_worlds=capacity if complete else 0,
                complete=complete,forward=sorted(images.values()),reverse=sorted(reverse))


def compare_graph(row, record, built, images):
    source, target = built.source, built.target
    assert row['route']==record['id'] and row['source']==packet(source)
    assert row['factors']==built.metadata['factor_trace'] and row['bound']==target.threshold
    (orders,), undirected, directed = row['shape']
    edges = [tuple(edge) for edge in (directed if target.arcs else undirected)]
    assert orders[int(target.arcs)]==target.graph.nvertices and tuple(sorted(edges))==target.graph.edges
    positions = {edge:i for i,edge in enumerate(edges)}
    slots = [positions[edge] for edge in target.graph.edges] if target.arcs else list(range(target.slots))
    expected = []
    for side,tag,word,restored,rank in row['forward']:
        assert all(type(bit) is bool for bit in word) and len(word)==target.slots
        image = tuple(word[i] for i in slots)
        expected.append([side,tag,render(target,image),restored,rank])
    strict_equal(sorted(expected),sorted(images.values()))
    complete = oracle_work(target,40_000)<=40_000
    if complete:
        assert images.keys()==target_census(target,independent=True)
    return complete


def compare(records, ordinary, graphs):
    checks = dict(profiles=0,tagged_witnesses=0,complete_targets=0,
                  lower_witness_width=0,equal_witness_width=0,higher_witness_width=0)
    comparisons = []
    for route_rows, observed, graph_target in ((ordinary,records[0],False),(graphs,records[1],True)):
        cases = [(r,p) for r in route_rows for p in SAMPLES]
        for row,(route,source) in zip(observed,cases,strict=True):
            built = _assemble(route,source)
            assert count_factor(built)==3 and built.target.size==built.predicted_size
            words = tuple(accepted(source))
            images = forward_pairs(built,words)
            if graph_target:
                complete = compare_graph(row,route,built,images)
            else:
                model = ordinary_profile(route,built,images)
                strict_equal(normalize(row),model)
                complete = model['complete']
            reference = build_route(route['reference_route'],source)
            candidate_bits = built.target.parameters['witness_bits']
            reference_bits = reference.target.parameters['witness_bits']
            comparisons.append(dict(route=route['id'],source_vertices=source.graph.nvertices,
                                    reference_bits=reference_bits,candidate_bits=candidate_bits))
            checks['lower_witness_width'] += candidate_bits<reference_bits
            checks['equal_witness_width'] += candidate_bits==reference_bits
            checks['higher_witness_width'] += candidate_bits>reference_bits
            checks['profiles'] += 1
            checks['tagged_witnesses'] += len(images)
            checks['complete_targets'] += complete
    return checks,comparisons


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
        HERE,research/'quadratic',research/'pseudo_boolean',research/'set_cover_ilp',
        research/'dominating_set',research/'graph_deletion',formal,formal/'vendor/palomar',
    ))
    files = {path for _,path in closure} | {pin,Path(__file__),HERE/'division_routes.py',HERE/'verify.py'}
    prior = [ROOT/'results'/name for name in ('cut-routes-lean.json','cut-odd-clique-lean.json')]
    inherited = {}
    for path in prior:
        report = json.loads(path.read_text(encoding='utf-8'))
        assert report['successful'] and report['sha256']
        for name,digest in report['sha256'].items():
            assert inherited.setdefault(name,digest)==digest, name
        files.add(path)
    files.update(ROOT/path for path in inherited)

    def hashes():
        return {p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in sorted(files)}

    before = hashes()
    assert all(before[path]==old for path,old in inherited.items()), 'Stale inherited cut evidence'
    cache = audited_library(ROOT,closure,before)
    assert cache, 'The checked Lean library is needed for the guarded route replay.'
    module,(imports,ordinary_calls,graph_calls),declarations,route_rows = generate(registry(),route_registry())
    assert not FORBIDDEN.search(module)
    with TemporaryDirectory(prefix='guarded-cut-routes-',dir=ROOT/'tmp') as tmp:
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
        audit = f'import {NAMESPACE}\n'+''.join(f'#print axioms {name}\n' for name in declarations)
        (work/'Audit.lean').write_text(audit,encoding='utf-8')
        axioms = {name:sorted(t.strip() for t in items.split(',') if t.strip())
                  for name,items in AXIOMS.findall(lean(work,'Audit.lean'))}
        assert set(axioms)==set(declarations) and all(set(a)<={'propext','Classical.choice','Quot.sound'}
                                                      for a in axioms.values())

        def replay(prelude, calls, batch):
            fixture = work/'GuardedFixtures.lean'
            records = []
            for begin in range(0,len(calls),batch):
                group = calls[begin:begin+batch]
                print('Replaying '+', '.join(call.split('"')[1] for call in group),flush=True)
                fixture.write_text(prelude+'\nset_option linter.unusedVariables false\ndef main : IO Unit := do\n'
                                   +'\n'.join(group)+'\n',encoding='utf-8')
                records.extend(json.loads(row) for row in lean(work,'--run',fixture.name).splitlines())
            return records

        graph_views = DELETION_PROBES.split('\ndef coverageProbe ',1)[0].replace(
            'NPFormal.RegisteredCoverageDeletion', f'NPFormal.{NAMESPACE}')
        graph_prelude = (f'import {NAMESPACE}\nimport OddCliqueRouteProbes\nimport Lean.Data.Json\n'
                         + SAT_SOURCE + graph_views + GRAPH_PROBE)
        records = replay(imports,ordinary_calls,4),replay(graph_prelude,graph_calls,1)
        ordinary = [r for r in route_rows if r['target'] not in TARGETS]
        graphs = [r for r in route_rows if r['target'] in TARGETS]
        checked,comparisons = compare(records,ordinary,graphs)
    assert before==hashes() and audited_library(ROOT,closure,before)
    report = dict(successful=True,toolchain=version,audited_declarations=axioms,conditional_routes=route_rows,
                  replay=checked,witness_width_comparisons=comparisons,sha256=before,memory=memory,
                  peak_job_commit_bytes=peak_memory())
    destination = ROOT/'results/cut-guarded-routes-lean.json'
    destination.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(checked,flush=True)


if __name__ == '__main__':
    main()
