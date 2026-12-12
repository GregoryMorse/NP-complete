"""Check the nine guarded set and domination routes through the deletion suffixes."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.formal.check_csp_routes import accepted, render
from np.families.deletions import oracle_work
from np.optimality.memory import limit_memory, peak_memory
from np.registry import registry
from np.research.dominating_set.verify import packet, samples
from np.research.graph_deletion.check_tight_cover import target_census
from np.research.graph_deletion.lean_replay import AXIOMS, FORBIDDEN
from np.research.graph_deletion.verify_fan import SAT_SOURCE, local_proof_closure
from np.research.lean_route_build import audited_library, build_local
from np.routing import build_route, route_registry

from .deletion_routes import IMPORTS, NAMESPACE, PROBE_IMPORTS, generate, selected


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DELETION = ROOT / 'research/graph_deletion'
DOMINATION = ROOT / 'research/dominating_set'

PROBES = """
open Lean NPFormal.CSPRouteProbes NPFormal.ReductionRoute NPFormal.RegisteredCoverageDeletion

structure TargetView (Q : Problem) where
  graph : Q.Instance → Target
  word : (q : Q.Instance) → Solutions Q q → List Bool

def fanView (mode : DeletionFan.Mode) : TargetView (fanProblem mode) where
  graph p := p
  word p w := (DeletionFan.emittedVertices p.graph).map w.val

def portView : TargetView portProblem where
  graph p := p
  word p w := (DeletionPorts.emittedArcs p.graph).map w.val

def coverageProbe {P Q : Problem} (id : String) (route : Route P Q)
    (one : ∀ p, (factorTrace route p).prod=1) (source : View P) (target : TargetView Q) : IO Unit := do
  for p in source.samples do
    let q := evaluate route p
    let graph := target.graph q
    let codec := exactWitnesses route p (one p)
    let images := (source.models p).map fun w =>
      let out := codec.encode w
      Json.arr #[source.word p w,toJson (target.word q out),source.word p (codec.decode out)]
    IO.println (Json.mkObj [
      ("route",toJson id),("source",source.data p),("factors",toJson (factorTrace route p)),
      ("bound",toJson graph.budget),("shape",toJson (graphShapes graph.graph)),
      ("forward",toJson images)
    ]).compress
"""


def replay(records, route_rows):
    complete = pairs = 0
    examples = [(r, source) for r in route_rows for source in samples(r['source'], False)]
    for row, (route, source) in zip(records, examples, strict=True):
        assert row['route'] == route['id'] and row['source'] == packet(source)
        got = build_route(route['id'], source)
        target = got.target
        assert row['factors'] == [1]*len(route['steps']) and row['bound'] == target.threshold
        (orders,), undirected, directed = row['shape']
        edges = [tuple(edge) for edge in (directed if target.arcs else undirected)]
        assert orders[int(target.arcs)] == target.graph.nvertices
        assert tuple(sorted(edges)) == target.graph.edges
        order = {edge: i for i, edge in enumerate(edges)}
        slots = [order[edge] for edge in target.graph.edges] if target.arcs else list(range(target.slots))
        accepted_words = list(accepted(source))
        by_code = {render(source, word): word for word in accepted_words}
        assert {code for code, _, _ in row['forward']} == set(by_code)
        assert len(row['forward']) == len(by_code)
        images = set()
        for code, bitmap, restored in row['forward']:
            word = by_code[code]
            mapped = tuple(bitmap[i] for i in slots)
            assert code == restored and all(type(bit) is bool for bit in mapped)
            assert mapped == got.encode(word) and got.decode(mapped) == word
            images.add(mapped)
        assert len(images) == len(accepted_words)
        pairs += len(images)
        if oracle_work(target, 40_000) <= 40_000:
            assert images == target_census(target, independent=True)
            complete += 1
    return dict(routes=len(route_rows),profiles=len(examples),complete_targets=complete,round_trips=pairs)


def main():
    memory = limit_memory(1200)
    formal = ROOT / 'formal'
    pin = formal / 'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/', '--').replace(':', '---')
    local = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', local if local.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    closure = local_proof_closure((*IMPORTS,*PROBE_IMPORTS), (HERE, DOMINATION, DELETION, formal, formal/'vendor/palomar'))
    files = [source for _, source in closure] + [pin,Path(__file__)]
    files += [ROOT / path for path in (
        'reductions.json','routes.json','reduction_formulas.json','registry.py','routing.py','formulas.py',
        'set_cover.py','set_sizes.py','transforms/domination.py','transforms/deletions.py','transforms/ilp_cnf.py',
        'encodings/deletion_layout.py','encodings/deletion_sizes.py','encodings/size_maps.py',
        'families/deletions.py','families/domination.py','formal/check_csp_routes.py',
        'optimality/memory.py','research/lean_route_build.py','research/dominating_set/verify.py',
        'research/dominating_set/routes.py','research/set_cover_ilp/verify.py','research/set_cover_ilp/routes.py',
        'research/set_cover_ilp/deletion_routes.py','research/graph_deletion/typed_routes.py',
        'research/graph_deletion/verify_fan.py','research/graph_deletion/check_tight_cover.py',
        'research/graph_deletion/lean_replay.py',
    )] + list(formal.glob('generate_*.py'))

    def hashes():
        return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in files}

    before = hashes()
    cache = audited_library(ROOT, closure, before)
    assert cache, 'The checked Lean library is needed for the focused route replay.'
    data, catalogue = registry(), route_registry()
    source, calls, declared, ids = generate(data, catalogue)
    names = [f'NPFormal.{NAMESPACE}.{name}{suffix}' for name in declared
             for suffix in ('','_factor','_witnesses')]
    assert not FORBIDDEN.search(source)
    with TemporaryDirectory(prefix='coverage-deletion-', dir=ROOT/'tmp') as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(work,cache[0]))))

        def lean(cwd, *args):
            run = subprocess.run([str(executable),'-j','1','-s','8192',*args], cwd=cwd,
                                 env=env, encoding='utf-8', capture_output=True, timeout=180)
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
        template = (f'import {NAMESPACE}\nimport DominationProbes\nimport Lean.Data.Json\n'
                    + SAT_SOURCE + PROBES + '\ndef main : IO Unit := do\n')
        checks = []
        fixture = work/'CoverageDeletionFixtures.lean'
        for call in calls.splitlines():
            fixture.write_text(template+call+'\n',encoding='utf-8')
            checks.extend(json.loads(row) for row in lean(work,'--run',fixture.name).splitlines())
        route_rows = selected(catalogue)
        checked = replay(checks,route_rows)
    assert before == hashes() and audited_library(ROOT,closure,before)
    report = dict(successful=True,toolchain=version,audited_declarations=axioms,routes=ids,
                  route_steps={r['id']:r['steps'] for r in route_rows},replay=checked,
                  sha256=before,memory=memory,peak_job_commit_bytes=peak_memory())
    output = ROOT/'results/coverage-deletion-routes-lean.json'
    output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(checked,flush=True)


if __name__ == '__main__':
    main()
