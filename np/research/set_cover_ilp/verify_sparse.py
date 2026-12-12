"""Audit bounded-set count and resolved-budget proofs against the checked Lean library."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from np.optimality.memory import limit_memory, peak_memory
from np.research.graph_deletion.lean_replay import AXIOMS, FORBIDDEN
from np.research.graph_deletion.verify_fan import local_proof_closure


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = ('SetCoverILP', 'MinimalCoverage', 'SparseCountCapacity', 'ResolvedCoverage',
           'GuardedCoverage', 'GuardedExtremes')
THEOREMS = tuple('NPFormal.SparseBoundedSets.' + name for name in (
    'truth_iff', 'source_count', 'minimumWitnesses', 'exact_attainment', 'decision_zero_payload',
    'dense_payload_lower', 'strict_lower', 'minimumStrictWitnesses', 'strict_attainment',
))
RESOLVED_THEOREMS = tuple('NPFormal.ResolvedCoverage.' + name for name in (
    'semantics', 'reduction', 'parameters', 'minimum', 'falseWitnesses', 'falseReduction',
    'falseUniform', 'falseMinimum',
))
EXTREME_THEOREMS = tuple('NPFormal.GuardedExtremes.' + name for name in (
    'emptyUniform', 'sole_unique', 'singletonUniform', 'free_count', 'free_parameters',
    'singleton_minimum', 'exact_dominates',
))
BOUNDARIES = """
namespace CoverageBoundaries
open NPFormal
open BinaryILP ResolvedCoverage

def redundant : SetInstance := ⟨3,2,fun e i => e.val == 1 || i.val == 0,100⟩
def free (n : Nat) (k : Int) : SetInstance := ⟨0,n,fun e _ => Fin.elim0 e,k⟩
def missing : SetInstance := ⟨1,2,fun _ _ => false,2⟩
def missingProof : emptyCover.Instance := ⟨missing,Or.inr ⟨⟨0,by decide⟩,fun _ => rfl⟩⟩
def negativeProof : emptyCover.Instance := ⟨free 2 (-1),Or.inl (by decide)⟩
def zeroBudget : SetInstance := ⟨1,2,fun _ _ => true,0⟩

theorem minimal_rows_keep_both_models :
    let p := output redundant
    (p.n,p.rows.length,nonzeros p,p.coefficientBits,p.rhsBits,payload p,ILPCountBounds.models p)
      = (2,1,1,1,1,3,2) := by decide

theorem vacuous_budget_at_equality :
    let p := reduction.map ⟨free 2 2,by decide⟩
    (p.rows.length,payload p,ILPCountBounds.models p) = (0,0,4) := by decide

theorem zero_coordinates_and_obligations :
    let p := reduction.map ⟨free 0 0,by decide⟩
    (p.n,p.rows.length,payload p,ILPCountBounds.models p) = (0,0,0,1) := by decide

theorem active_budget_requires_its_filter :
    ILPCountBounds.models (MinimalCoverage.coverILP.map (free 2 1)) = 3 ∧
      ILPCountBounds.models (output (free 2 1)) = 4 := by decide

theorem missing_obligation_has_minimum_false_format :
    let p := falseReduction.map missingProof
    (p.n,p.rows.length,payload p,ILPCountBounds.models p) = (0,1,1,0) := by decide

theorem negative_budget_has_valid_factor_two :
    let r := falseUniform 2 (by decide)
    (r.factor negativeProof,ILPCountBounds.models (r.map negativeProof)) = (2,0) := by decide

theorem binary_universe_reference_has_strict_increase :
    ILPCountBounds.models (ILPCountBounds.negativeOR 2) = 3 ∧
      ILPCountBounds.models (ILPCountBounds.strictOR 2) = 6 := by decide

theorem guarded_singleton_strict_increase :
    let p := free 2 0
    let r := GuardedExtremes.singletonUniform
    let proof : GuardedExtremes.singletonCover.Instance := ⟨p,by decide⟩
    (ILPCountBounds.models (GuardedCoverage.output p),r.factor proof,
      ILPCountBounds.models (r.map proof)) = (1,2,2) := by decide

theorem infeasible_zero_budget_recovers_zero :
    let r := GuardedExtremes.emptyUniform 2 (by decide)
    let proof : GuardedExtremes.rejectedCover.Instance := ⟨zeroBudget,by decide⟩
    (r.factor proof,ILPCountBounds.models (r.map proof)) = (2,0) := by decide

end CoverageBoundaries
"""
BOUNDARY_THEOREMS = tuple('CoverageBoundaries.' + name for name in (
    'minimal_rows_keep_both_models', 'vacuous_budget_at_equality', 'zero_coordinates_and_obligations',
    'active_budget_requires_its_filter', 'missing_obligation_has_minimum_false_format',
    'negative_budget_has_valid_factor_two', 'binary_universe_reference_has_strict_increase',
    'guarded_singleton_strict_increase', 'infeasible_zero_budget_recovers_zero',
))


def main():
    memory = limit_memory(1100)
    formal = ROOT / 'formal'
    pin = formal / 'lean-toolchain'
    version = pin.read_text(encoding='utf-8').strip()
    release = version.replace('/', '--').replace(':', '---')
    local = formal / '.lake/elan'
    elan = Path(os.environ.get('ELAN_HOME', local if local.is_dir() else Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    baseline = formal / 'verification.json'
    report = json.loads(baseline.read_text(encoding='utf-8'))
    cached = formal / '.lake/build/lib/lean'
    closure = local_proof_closure(MODULES, (HERE, formal, formal / 'vendor/palomar'))
    inputs = [p for _, p in closure] + [baseline, pin, Path(__file__), ROOT / 'optimality/memory.py',
                                      ROOT / 'research/graph_deletion/lean_replay.py',
                                      ROOT / 'research/graph_deletion/verify_fan.py']

    def hashes():
        return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in inputs}

    before = hashes()
    assert report['successful'] and all(
        digest == report['sha256'].get(key) for key, digest in before.items()
        if key.startswith('formal/') and key.endswith('.lean'))
    scratch = ROOT / 'tmp'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='sparse-set-count-', dir=scratch) as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (work, cached))))

        def lean(cwd, *args):
            run = subprocess.run([str(executable), '-j', '1', *args], cwd=cwd, env=env,
                                 capture_output=True, encoding='utf-8', timeout=120)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
            return run.stdout

        for module in MODULES:
            p = HERE / f'{module}.lean'
            assert not FORBIDDEN.search(p.read_text(encoding='utf-8')), p.name
            lean(HERE, '-o', str(work / f'{module}.olean'), p.name)
        expected = THEOREMS + RESOLVED_THEOREMS + EXTREME_THEOREMS + BOUNDARY_THEOREMS
        audit = 'import SparseCountCapacity\nimport GuardedExtremes\n' + BOUNDARIES
        audit += ''.join(f'#print axioms {n}\n' for n in expected)
        (work / 'Audit.lean').write_text(audit, encoding='utf-8')
        pairs = AXIOMS.findall(lean(work, 'Audit.lean'))
    axioms = {name: sorted(a.strip() for a in raw.split(',') if a.strip()) for name, raw in pairs}
    assert len(pairs) == len(expected) and set(axioms) == set(expected)
    assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())
    assert before == hashes()
    answer = dict(successful=True, toolchain=version, sha256=before, audited_declarations=axioms,
                  memory=memory, peak_job_commit_bytes=peak_memory())
    output = ROOT / 'results/set-cover-sparse-count-lean.json'
    output.write_text(json.dumps(answer, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(f'{len(axioms)} declarations checked. Peak {answer["peak_job_commit_bytes"]} bytes.')


if __name__ == '__main__':
    main()
