"""Audit the odd-clique guard and the uniform tagged codec against Python."""

from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.families.cuts import MaxCut
from np.formal.check_csp_routes import accepted
from np.formal.check_numeric_ilp import strict_equal
from np.formal.check_numeric_routes import data
from np.formal.check_sat_subset_sum import code
from np.graphs import Graph
from np.optimality.memory import limit_memory, peak_memory
from np.reductions import count_factor, decode_with_tag, encode_with_tag, recover_count
from np.research.graph_deletion.lean_replay import AXIOMS
from np.research.graph_deletion.verify_fan import local_proof_closure
from np.research.lean_route_build import audited_library, build_local

from .division import odd_clique_division


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROOFS = (
    'NPFormal.FlagMargin.rankEquiv', 'NPFormal.FlagMargin.clear_omission',
    'NPFormal.OddCliqueGap.accepted_score', 'NPFormal.OddCliqueGuard.guard_iff',
    'NPFormal.OddCliqueGuard.cut_score', 'NPFormal.OddCliqueGuard.qualifying_score',
    'NPFormal.CutDivision.encode_decode', 'NPFormal.CutDivision.decode_encode',
    'NPFormal.CutDivision.reduction', 'NPFormal.CutDivision.strict',
    'NPFormal.CutDivision.count_law', 'NPFormal.CutDivision.recover_count',
    'NPFormal.CutDivision.parameters', 'NPFormal.CutDivision.exact_savings',
    'NPFormal.CutDivision.strict_layout_minimum',
)


def profiles():
    cases = {}
    for n in range(5):
        pairs = tuple(combinations(range(n),2))
        for mask in range(1 << len(pairs)):
            edges = tuple(edge for i,edge in enumerate(pairs) if mask & (1 << i))
            for k in range(-1,len(edges)+2):
                cases[n,edges,k] = MaxCut(Graph(n,edges,False),k)

    for order in (3,5,7):
        half = order // 2
        top = half * (half+1)
        for n,vertices in ((order,range(order)),(order+1,range(1,order+1)),
                           (order+2,(0,*range(2,order+1)))):
            edges = tuple(combinations(vertices,2))
            for k in (top-2,top-1,top):
                cases[n,edges,k] = MaxCut(Graph(n,edges,False),k)
            cases[n,edges[1:],top-1] = MaxCut(Graph(n,edges[1:],False),top-1)
    for k in (-(2**127),2**127):
        cases[3,((0,1),(0,2),(1,2)),k] = MaxCut(Graph(3,((0,1),(0,2),(1,2)),False),k)
    return tuple(cases.values())


def packet(source):
    return dict(n=source.graph.nvertices,edges=source.graph.edges,threshold=source.threshold)


def compare_observations(cases, records):
    stats = dict(profiles=len(cases),admitted=0,rejected=0,complete_targets=0,
                 source_witnesses=0,tagged_witnesses=0,complete_witnesses=0)
    divisors = set()
    for source,observed in zip(cases,records,strict=True):
        try:
            reduced = odd_clique_division(source)
        except ValueError:
            strict_equal(observed,dict(accepted=False))
            stats['rejected'] += 1
            continue
        factor = count_factor(reduced)
        assert factor>1 and reduced.target.size==reduced.predicted_size
        divisors.add(factor)
        stats['admitted'] += 1
        witnesses = tuple(accepted(source))
        stats['source_witnesses'] += len(witnesses)
        forward = []
        images = set()
        for side in witnesses:
            for tag in range(factor):
                lifted = encode_with_tag(reduced,side,tag)
                restored,rank = decode_with_tag(reduced,lifted)
                assert (restored,rank)==(side,tag) and lifted not in images
                images.add(lifted)
                forward.append([code(side),tag,code(lifted),code(restored),rank])
        assert recover_count(reduced,len(images))==len(witnesses)
        stats['tagged_witnesses'] += len(images)
        backward = None
        if reduced.target.nvars<=15:
            census = set(accepted(reduced.target))
            assert images==census
            stats['complete_targets'] += 1
            stats['complete_witnesses'] += len(census)
            backward = []
            for target in census:
                side,tag = decode_with_tag(reduced,target)
                restored = encode_with_tag(reduced,side,tag)
                assert restored==target
                backward.append([code(target),code(side),tag,code(restored)])
            backward.sort()
        strict_equal(observed,dict(accepted=True,factor=factor,target=data(reduced.target),
                                   forward=sorted(forward),backward=backward))
    assert divisors=={3,7,13} and stats['rejected'] and stats['complete_targets']
    return stats | dict(divisors=sorted(divisors))


def main():
    memory = limit_memory(1450)
    formal = ROOT/'formal'
    pin = formal/'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/','--').replace(':','---')
    local = formal/'.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME',local if local.is_dir() else Path.home()/'.elan'))
    executable = elan/'toolchains'/release/'bin'/('lean.exe' if os.name == 'nt' else 'lean')
    closure = local_proof_closure(('OddCliqueFixtures',),(
        HERE,ROOT/'research/quadratic',formal,formal/'vendor/palomar',
    ))
    files = {path for _,path in closure} | {pin,Path(__file__),HERE/'decision.py',HERE/'division.py'}
    files.update(ROOT/path for path in (
        'classic.py','reductions.py','graphs.py','families/cuts.py','families/common.py',
        'formal/check_csp_routes.py','formal/check_numeric_routes.py','formal/check_numeric_ilp.py',
        'formal/check_sat_subset_sum.py','research/lean_route_build.py',
        'research/graph_deletion/lean_replay.py','research/graph_deletion/verify_fan.py',
        'optimality/memory.py',
    ))

    def hashes():
        return {p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in sorted(files)}

    before = hashes()
    cache = audited_library(ROOT,closure,before)
    assert cache, 'The checked Lean library is needed for the cut division replay.'
    with TemporaryDirectory(prefix='odd-clique-',dir=ROOT/'tmp') as tmp:
        work = Path(tmp)
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(work,cache[0]))))

        def lean(cwd,*args):
            run = subprocess.run([str(executable),'-j','1','-s','8192',*args],cwd=cwd,
                                 env=env,encoding='utf-8',capture_output=True,timeout=180)
            if run.returncode:
                raise RuntimeError(run.stdout+run.stderr)
            return run.stdout

        build_local(lean,ROOT,work,closure)
        audit = 'import CutDivision\n'+''.join(f'#print axioms {name}\n' for name in PROOFS)
        (work/'Audit.lean').write_text(audit,encoding='utf-8')
        axioms = {name:sorted(t.strip() for t in items.split(',') if t.strip())
                  for name,items in AXIOMS.findall(lean(work,'Audit.lean'))}
        assert set(axioms)==set(PROOFS) and all(set(a)<={'propext','Classical.choice','Quot.sound'}
                                                for a in axioms.values())
        cases = profiles()
        fixtures = work/'profiles.json'
        fixtures.write_text(json.dumps(list(map(packet,cases))),encoding='utf-8')
        print(f'Replaying {len(cases)} normalized graphs and thresholds',flush=True)
        result = lean(HERE,'--run','OddCliqueFixtures.lean',str(fixtures))
        checked = compare_observations(cases, map(json.loads,result.splitlines()))
    assert before==hashes() and audited_library(ROOT,closure,before)
    report = dict(successful=True,toolchain=version,audited_declarations=axioms,replay=checked,
                  sha256=before,memory=memory,peak_job_commit_bytes=peak_memory())
    output = ROOT/'results/cut-odd-clique-lean.json'
    output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(checked,flush=True)


if __name__ == '__main__':
    main()
