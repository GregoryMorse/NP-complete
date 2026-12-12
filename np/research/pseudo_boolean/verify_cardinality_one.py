"""Audit the fixed-coordinate exactly-one size theorem and its registered emitter."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.families.numeric import SubsetSum
from np.optimality.memory import limit_memory, peak_memory
from np.registry import build_reduction
from np.research.graph_deletion.lean_replay import AXIOMS, FORBIDDEN
from np.research.graph_deletion.verify_fan import local_proof_closure
from np.research.lean_route_build import audited_library, build_local

from .verify import pb


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
THEOREMS = tuple(f'NPFormal.CardinalityOne.{name}' for name in ('semantics', 'parameters', 'minimum'))
WIDTHS = tuple(range(9))
FIXTURE = """
import CardinalityOne
import Lean.Data.Json
open Lean NPFormal
def snapshot (n : Nat) : List Nat :=
  let q := CardinalityOne.output n
  [q.n,q.rows.length,BinaryILP.nonzeros q,q.coefficientBits,q.rhsBits,
    BinaryILP.payload q,ILPCountBounds.models q]
"""


def replay(records):
    models = 0
    for n, observed in zip(WIDTHS,records,strict=True):
        source = pb(n,((1,)*n,),(1,),('=',))
        signed = build_reduction('C02',source)
        summed = build_reduction('K25-ilp-subset-sum',SubsetSum((1,)*n,1,1,1))
        assert signed.target == summed.target
        params = signed.target.parameters
        keys = ('n','m','nnz','b_A','b_rhs','integer_payload_bits')
        assert observed == [*(params[key] for key in keys),n]
        if n>=2:
            assert observed[:-1] == [n,2,2*n,2,2,4*n+4]
        for code in range(1<<n):
            word = tuple(bool(code&(1<<i)) for i in range(n))
            truth = sum(word)==1
            assert signed.target.accepts(word)==source.accepts(word)==truth
            if truth:
                for bridge in (signed,summed):
                    assert bridge.encode(word)==word and bridge.decode(word)==word
                models += 1
    return dict(widths=list(WIDTHS),worlds=sum(2**n for n in WIDTHS),source_and_target_models=models)


def main():
    memory = limit_memory(1200)
    formal = ROOT/'formal'
    pin = formal/'lean-toolchain'
    toolchain = pin.read_text(encoding='utf-8').strip()
    release = toolchain.replace('/','--').replace(':','---')
    local = formal/'.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME',local if local.is_dir() else Path.home()/'.elan'))
    executable = elan/'toolchains'/release/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    closure = local_proof_closure(('CardinalityOne',),(HERE,ROOT/'research/set_cover_ilp',formal,formal/'vendor/palomar'))
    paths = [source for _,source in closure] + [pin,Path(__file__)]
    paths += [ROOT / path for path in (
        'reductions.json','registry.py','classic.py','formulas.py','families/linear.py','families/numeric.py',
        'transforms/constraints.py','transforms/numeric.py','encodings/constraint_sizes.py',
        'optimality/memory.py','research/lean_route_build.py','research/graph_deletion/verify_fan.py',
        'research/graph_deletion/lean_replay.py','research/pseudo_boolean/verify.py',
    )]

    def hashes():
        return {p.relative_to(ROOT).as_posix():sha256(p.read_bytes()).hexdigest() for p in paths}

    before = hashes()
    cache = audited_library(ROOT,closure,before)
    assert cache, 'The checked Lean library is needed for the exactly-one audit.'
    with TemporaryDirectory(prefix='cardinality-one-',dir=ROOT/'tmp') as tmp:
        work = Path(tmp)
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(work,cache[0]))))

        def lean(cwd,*args):
            run = subprocess.run([str(executable),'-j','1',*args],cwd=cwd,env=env,encoding='utf-8',
                                 capture_output=True,timeout=100)
            if run.returncode:
                raise RuntimeError(run.stdout+run.stderr)
            return run.stdout

        assert not FORBIDDEN.search((HERE/'CardinalityOne.lean').read_text(encoding='utf-8'))
        build_local(lean,ROOT,work,closure)
        (work/'Audit.lean').write_text('import CardinalityOne\n'+''.join(
            f'#print axioms {name}\n' for name in THEOREMS),encoding='utf-8')
        axioms = {name:sorted(a.strip() for a in raw.split(',') if a.strip())
                  for name,raw in AXIOMS.findall(lean(work,'Audit.lean'))}
        assert set(axioms)==set(THEOREMS) and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in axioms.values())
        (work/'Fixtures.lean').write_text(FIXTURE+
            f'\ndef main : IO Unit := IO.println (toJson ({list(WIDTHS)}.map snapshot)).compress\n',encoding='utf-8')
        checked = replay(json.loads(lean(work,'--run','Fixtures.lean')))
    assert before==hashes() and audited_library(ROOT,closure,before)
    report = dict(successful=True,toolchain=toolchain,audited_declarations=axioms,replay=checked,
                  sha256=before,memory=memory,peak_job_commit_bytes=peak_memory())
    output = ROOT/'results/pseudo-boolean-cardinality-one-lean.json'
    output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(checked,flush=True)


if __name__ == '__main__':
    main()
