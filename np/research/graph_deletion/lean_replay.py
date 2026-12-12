"""Build focused graph-deletion proofs and replay their executable fixtures."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from np.optimality.memory import limit_memory, peak_memory

from .verify_fan import local_proof_closure


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RAW_VIEW_MODULES = (
    'TightCoverBudget', 'DeletionFan', 'DeletionPorts', 'DeletionCliqueBudget', 'DeletionCliqueAdapters',
    'DeletionArcTag', 'DeletionPortInventory', 'DeletionPortSwitches', 'DeletionPortProduct',
    'DeletionFanInventory', 'DeletionFanCells', 'DeletionFanCutTransport',
    'DeletionCoverGuard', 'DeletionGraphRelabel', 'DeletionFiniteLabels', 'DeletionFanRaw',
    'DeletionFanParser', 'DeletionBidirectedView', 'DeletionAsymmetricPorts', 'DeletionPortRaw', 'DeletionPortParser',
)
FORBIDDEN = re.compile(r'\b(sorry|admit|sorryAx|native_decide)\b|\bdecide\s+\+native|^\s*(axiom|unsafe|partial)\b', re.M)
DECLARATIONS = re.compile(r'^(?:structure|inductive|abbrev|def|theorem) ([^\s{:]+)', re.M)
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(dependencies, selected, inputs, replay, output):
    memory = limit_memory(1140)
    pin = ROOT / 'formal/lean-toolchain'
    release = pin.read_text(encoding='utf-8').strip().replace('/', '--').replace(':', '---')
    elan = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan'))
    executable = elan / 'toolchains' / release / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    formal = ROOT / 'formal/verification.json'
    canonical = json.loads(formal.read_text(encoding='utf-8'))
    assert canonical['successful']
    for name, value in canonical['sha256'].items():
        if name.startswith('formal/') and name.endswith('.lean'):
            assert sha(ROOT / name) == value, name
    roots = (HERE, ROOT / 'formal', ROOT / 'formal/vendor/palomar')
    closure = local_proof_closure((*dependencies, *selected), roots)
    proofs = [source for root, source in closure if root == HERE]
    sources = (*(source for _, source in closure), formal, pin, Path(__file__), HERE / 'verify_fan.py',
               ROOT / 'optimality/memory.py', *inputs)

    def snapshot():
        return {p.relative_to(ROOT).as_posix(): sha(p) for p in sources}

    before = snapshot()
    audited = []
    scratch = ROOT / 'tmp'
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix='deletion-lean-', dir=scratch) as temporary:
        work = Path(temporary)
        paths = (work, ROOT / 'formal/.lake/build/lib/lean')
        environment = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))

        def lean(*args, timeout=120):
            result = subprocess.run([str(executable), '-j', '1', '-s', '8192', *args], cwd=work, env=environment,
                                    capture_output=True, text=True, encoding='utf-8', timeout=timeout)
            if result.returncode:
                raise RuntimeError(result.stdout + result.stderr)
            return result.stdout

        for proof in proofs:
            source = proof.read_text(encoding='utf-8')
            assert not FORBIDDEN.search(source), proof.name
            (work / proof.name).write_text(source, encoding='utf-8')
            lean('-o', f'{proof.stem}.olean', proof.name)
            if proof.stem in selected:
                audited.extend(f'NPFormal.{proof.stem}.{name}' for name in DECLARATIONS.findall(source))
        audit = work / 'ProofAudit.lean'
        audit.write_text(''.join(f'import {name}\n' for name in selected) +
                         ''.join(f'#print axioms {name}\n' for name in audited), encoding='utf-8')
        pairs = AXIOMS.findall(lean(audit.name))
        axioms = {name: sorted(a.strip() for a in values.split(',') if a.strip()) for name, values in pairs}
        assert len(audited) == len(pairs) == len(axioms) and set(audited) == set(axioms)
        assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())
        comparison = replay(lean, work)
    assert before == snapshot()
    report = dict(successful=True, audited_declarations=axioms, replay=comparison, sha256=before,
                  memory=memory, peak_job_commit_bytes=peak_memory())
    (ROOT / 'results' / output).write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'Checked {len(axioms)} declarations. Replay {comparison}. Peak bytes {peak_memory()}.')
