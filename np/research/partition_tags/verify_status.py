"""Validate the current research proof/replay closure without canonical admission."""
import hashlib
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT))
from np.optimality.memory import limit_memory,peak_memory


def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    memory=limit_memory(120);folder=Path(__file__).resolve().parent
    names=['AnchorCore','AnchorPartition','SingleAnchor','Superincreasing','BooleanBranches','MarkerFrame',
        'ArithmeticScale','BalancedMarkers','SumFields','ZeroLayout','ZeroWeights','ZeroSound','ZeroStats',
        'ZeroSum','ZeroBounds','ZeroDominance','ReductionChoice','PartitionForward','ForwardCosts',
        'PartitionOrientation','CountedSpan','FreeThree','NumericTable','CachedNumeric','MaskColumns']
    proofs={};inputs={};receipts=[]
    for name in names:
        path=folder/(name+'.json');r=json.loads(path.read_text());assert r['successful']
        assert r['canonical_admission'] is False
        assert all(digest(ROOT/p)==h for p,h in r['sha256'].items()),name
        assert digest(folder/(name+'.lean'))==r['source_sha256']
        for declaration,axioms in r['audited_declarations'].items():
            assert declaration not in proofs and set(axioms)<={'propext','Classical.choice','Quot.sound'}
            proofs[declaration]=axioms
        inputs.update(r['sha256']);inputs[path.relative_to(ROOT).as_posix()]=digest(path);receipts.append(path.name)
    assert len(proofs)==336
    replay_names=['anchor_native_verification','balanced_native_verification','zero_native_verification',
        'free_three_native_verification','verify_zero_blocks']
    replay={}
    for name in replay_names:
        path=folder/(name+'.json');r=json.loads(path.read_text());assert r['successful']
        assert r['canonical_admission'] is False and r.get('production_admission',False) is False
        assert all(digest(ROOT/p)==h for p,h in r['sha256'].items()),name
        inputs.update(r['sha256']);inputs[path.relative_to(ROOT).as_posix()]=digest(path)
        replay[name]=dict(stats=r.get('stats'),peak_job_commit_bytes=r['peak_job_commit_bytes'],elapsed_seconds=r['elapsed_seconds'])
    path=ROOT/'np/results/fixture_stream_verification.json';r=json.loads(path.read_text());assert r['successful']
    assert all(digest(ROOT/p)==h for p,h in r['sha256'].items())
    inputs.update(r['sha256']);inputs[path.relative_to(ROOT).as_posix()]=digest(path)
    inputs[Path(__file__).relative_to(ROOT).as_posix()]=digest(Path(__file__))
    result=dict(successful=True,canonical_admission=False,production_admission=False,audited_declarations=len(proofs),
        declaration_names=list(proofs),proof_receipts=receipts,replays=replay,transport_checks=len(r['checks']),
        sha256=inputs,memory=memory,peak_job_commit_bytes=peak_memory(),
        historical_not_current=['np/results/normalization_batch_resolution.json',
            'np/research/partition_tags/zero_native_initial_attempt.json','np/research/partition_tags/zero_native_failure.json'],
        scope='Current source-pinned research closure only. No extra canonical coverage, production change, whole-grid optimum or novelty admission. Historical failures/earlier staging snapshots are retained and do not block these successful replays.')
    (folder/'verification_status.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print('Current research closure:',len(proofs),'audited declarations;',len(replay),'replays; transport checks',len(r['checks']))
    return 0


if __name__=='__main__':raise SystemExit(main())
