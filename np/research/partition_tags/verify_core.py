"""Pinned kernel/axiom audit and independent binary-tag arithmetic replay."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT))
from np.optimality.memory import limit_memory,peak_memory


def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    start=time.monotonic();memory=limit_memory(1000)
    source=Path(__file__).with_name('Superincreasing.lean')
    pinfile=ROOT/'np/formal/lean-toolchain';pin=pinfile.read_text().strip()
    lean=Path(os.environ.get('ELAN_HOME',Path.home()/'.elan'))/'toolchains'/pin.replace('/','--').replace(':','---')/'bin/lean.exe'
    text=source.read_text(encoding='utf-8')
    if re.search(r'\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|partial)\b',text,re.M):
        raise AssertionError('Unreviewed proof escape')
    inputs=(source,Path(__file__).resolve(),pinfile,ROOT/'np/optimality/memory.py')
    before={p.relative_to(ROOT).as_posix():digest(p) for p in inputs}
    names=['NPFormal.PartitionTags.'+n for n in re.findall(r'^(?:def|theorem) (\w+)',text,re.M)]
    fixture='\n#eval IO.println ("TAG_FIXTURES:" ++ reprStr ((List.range 5).flatMap (fun mass => (List.range 9).map (fun n => [mass,n] ++ NPFormal.PartitionTags.tagsFrom (mass+1) n))))\n'
    p=subprocess.run([str(lean),'-j','1','--stdin'],input=text+'\n'+'\n'.join('#print axioms '+n for n in names)+fixture,
        capture_output=True,text=True,encoding='utf-8',timeout=180)
    if p.returncode:
        print(p.stdout+p.stderr)
        return p.returncode
    audited={}
    for item in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",p.stdout):
        used=[a.strip() for a in (item.group(2) or '').split(',') if a.strip()]
        assert set(used)<={'propext','Classical.choice','Quot.sound'}
        audited[item.group(1)]=used
    assert len(names)==len(set(names)) and set(audited)==set(names)
    marker='TAG_FIXTURES:';assert p.stdout.count(marker)==1
    rows=json.loads(p.stdout.split(marker)[1])
    expected=[[mass,n]+[(mass+1)*2**k for k in range(n)] for mass in range(5) for n in range(9)]
    assert rows==expected
    assert all(digest(ROOT/path)==h for path,h in before.items())
    result=dict(successful=True,canonical_admission=False,full_partition_constructor_proved=False,
        source_sha256=digest(source),sha256=before,audited_declarations=audited,axiom_log=p.stdout.split(marker)[0],
        fixtures=rows,memory=memory,peak_job_commit_bytes=peak_memory(),elapsed_seconds=time.monotonic()-start,
        scope='All-arity pointwise minimum in the explicitly superincreasing integer-tag class above bounded source mass; binary attainment, exact geometric sum, signed noncancellation and Boolean-pair characterization. Complete production partition constructor/codec/parameter refinement remains open.')
    source.with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print('Partition tag core:',len(audited),'declarations and',len(rows),'native tag sequences checked; peak',peak_memory())
    return 0


if __name__=='__main__':main()
