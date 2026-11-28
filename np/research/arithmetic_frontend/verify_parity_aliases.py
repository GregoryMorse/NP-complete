"""Check the old parity-census entry point against current canonical evidence."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from np.optimality.memory import limit_memory, peak_memory


def main():
    memory = limit_memory(1000)
    started = time.perf_counter()
    formal_path = ROOT/'formal/verification.json'
    formal = json.loads(formal_path.read_text(encoding='utf-8'))
    if not formal['successful'] or not all(
        hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest
        for name, digest in formal['sha256'].items()
    ):
        raise AssertionError('current successful canonical evidence is required')
    pin = (ROOT/'formal/lean-toolchain').read_text(encoding='utf-8').strip()
    binary = Path(os.environ.get('ELAN_HOME', Path.home()/'.elan'))/'toolchains'/pin.replace('/', '--').replace(':', '---')/'bin'/('lean.exe' if os.name == 'nt' else 'lean')
    source = HERE/'ParitySliceCapacity.lean'
    run = subprocess.run([str(binary), str(source)], cwd=ROOT/'formal',
        env=dict(os.environ, LEAN_PATH=str(ROOT/'formal/.lake/build/lib/lean')),
        capture_output=True, text=True, encoding='utf-8', timeout=60)
    if run.returncode:
        raise RuntimeError(run.stdout+'\n'+run.stderr)
    axioms = {}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", run.stdout):
        used = [s.strip() for s in (match.group(2) or '').split(',') if s.strip()]
        if not set(used) <= {'propext', 'Classical.choice', 'Quot.sound'}:
            raise AssertionError(match.group(0))
        axioms[match.group(1)] = used
    expected = {'capacity', 'maximum_patterns', 'maximum_balanced', 'fixed_capacity'}
    if len(axioms) != 4 or {name.rsplit('.', 1)[1] for name in axioms} != expected:
        raise AssertionError('incomplete compatibility audit')
    canonical_names = {'NPFormal.ParityCensus.'+name for name in expected}
    if not canonical_names <= set(formal['audited_declarations']):
        raise AssertionError('compatibility lemmas missing from canonical audit')
    files = [source, Path(__file__).resolve(), formal_path, ROOT/'formal/NPFormal/ParityCensus.lean']
    report = dict(successful=True, canonical_admission=True, compatibility_only=True,
        adds_coverage=False, canonical_verification='formal/verification.json',
        audited_declarations=axioms, axiom_log=run.stdout,
        scope='Compatibility aliases of four canonical finite parity census lemmas. Ordinary-CNF, count and minimum-helper size proofs are recorded in the canonical ParityBounds audit. This receipt adds no grid or theorem coverage.',
        elapsed_seconds=time.perf_counter()-started, memory=memory,
        peak_job_commit_bytes=peak_memory(),
        sha256={str(p.relative_to(ROOT.parent)).replace('\\', '/'): hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
    (HERE/'parity_slice_verification.json').write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({k: v for k, v in report.items() if k not in ('sha256', 'axiom_log', 'audited_declarations')}, indent=2))


if __name__ == '__main__':
    main()
