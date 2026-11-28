"""Separate kernel audit of symbolic projection/majority width obstructions."""
import hashlib
import copy
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from np.optimality.memory import limit_memory, peak_memory


FIXTURE = r'''
open Lean NPFormal.MajorityClosure
open NPFormal.GadgetSubstitution
def majorityCode {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum
def emitCounter (name : String) (n : Nat) (relation : (Fin n → Bool) → Bool)
    (a b c : Nat) : IO Unit := do
  let merged := combine (bits n a) (bits n b) (bits n c)
  IO.println (Json.mkObj [("name",toJson name),("n",toJson n),
    ("truth",toJson ((List.range (2^n)).map (fun u => relation (bits n u)))),
    ("triple",toJson [a,b,c]),("majority",toJson (majorityCode merged)),
    ("accepted",toJson (relation merged))]).compress

def emitFibers {b n : Nat} (name : String) (division : Bool) (rows : Formula (Fin n))
    (retain : Fin b → Fin n) : IO Unit := do
  for u in List.range (2^b) do
    IO.println (Json.mkObj [("fiber_name",toJson name),("division",toJson division),
      ("boundary_n",toJson b),("target_n",toJson n),("u",toJson u),
      ("count",toJson (fiberCount rows retain (bits b u)))]).compress

def emitBoth {b n : Nat} (name : String) (rows : Formula (Fin n)) (retain : Fin b → Fin n) : IO Unit := do
  emitFibers name false rows retain
  emitFibers name true (NPFormal.CNFFreeBit.rows rows) (fun i => (retain i).castSucc)
def main : IO Unit := do
  emitCounter "half" 4 (fun w => decide (halfAdder w)) 0 5 6
  emitCounter "full" 5 (fun w => decide (fullAdder w)) 0 9 10
  emitCounter "xor" 3 (fun w => decide (xorGate w)) 0 5 6
  emitCounter "and" 3 (fun w => decide (andGate w)) 1 2 7
  emitCounter "or" 3 (fun w => decide (orGate w)) 0 5 6
  emitBoth "half" (NPFormal.HalfAdderCell.rows (n:=2) ⟨0,true⟩ ⟨1,true⟩) id
  emitBoth "full" (NPFormal.FullAdderCell.rows (n:=3) ⟨0,true⟩ ⟨1,true⟩ ⟨2,true⟩)
    (fun i : Fin 5 => if h : i.val<3 then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩)
  emitBoth "and" (NPFormal.BooleanCells.andRows (n:=2) ⟨0,true⟩ ⟨1,true⟩) id
  emitBoth "or" (NPFormal.BooleanCells.orRows (n:=2) ⟨0,true⟩ ⟨1,true⟩) id
  emitBoth "xor" (NPFormal.BooleanCells.xorRows (n:=2) ⟨0,true⟩ ⟨1,true⟩) id
'''


def truth(name, u):
    w = tuple(bool(u >> i & 1) for i in range(5))
    if name == 'half':
        return int(w[0])+int(w[1]) == int(w[2])+2*int(w[3])
    if name == 'full':
        return sum(w[:3]) == int(w[3])+2*int(w[4])
    if name == 'xor':
        return w[2] == (w[0] != w[1])
    if name == 'and':
        return w[2] == all(w[:2])
    if name == 'or':
        return w[2] == any(w[:2])
    raise AssertionError('unknown relation')


def majority(a, b, c):
    return (a & b) | (a & c) | (b & c)


def check_fibers(records):
    from np.circuits import CircuitCNF
    expected=[];models={};worlds=0
    for name,b in [('half',4),('full',5),('and',3),('or',3),('xor',3)]:
        c=CircuitCNF(3 if name=='full' else 2,constant=False)
        if name=='half':c.half_adder(1,2)
        elif name=='full':c.full_adder(1,2,3)
        elif name=='and':c.and_gate(1,2)
        elif name=='or':c.or_gate((1,2))
        else:c.xor_gate(1,2)
        target=c.finish();retain=(0,1,2,4,5) if name=='full' else tuple(range(b))
        for division in (False,True):
            n=target.nvars+division;counts=[0]*2**b
            for raw in range(2**n):
                bits=tuple(bool(raw>>i&1) for i in range(n))
                if target.accepts(bits[:target.nvars]):
                    u=sum(int(bits[j])<<i for i,j in enumerate(retain));counts[u]+=1
            for u,count in enumerate(counts):
                if count!=int(truth(name,u))*(2 if division else 1):
                    raise AssertionError('native retained-boundary count differs from the integer relation')
                expected.append(dict(fiber_name=name,division=division,boundary_n=b,target_n=n,u=u,count=count))
            models[name,division]=sum(counts);worlds+=2**n
    if records!=expected or any(type(r[k]) is not int for r in records for k in ('boundary_n','target_n','u','count')) \
            or any(type(r['division']) is not bool for r in records):
        raise AssertionError('complete typed actual-emitter fiber inventory required')
    if any(models[name,True]!=2*models[name,False] or not models[name,False] for name in ('half','full','and','or','xor')):
        raise AssertionError('each strict same-source case must have a positive count increase')
    return dict(profiles=10,boundary_fibers=len(records),target_worlds=worlds,
                exact_models=sum(models[name,False] for name in ('half','full','and','or','xor')),
                strict_models=sum(models[name,True] for name in ('half','full','and','or','xor')))


def reject_fiber_corruptions(records):
    changes=[('wrong-fiber-count',lambda r:r[0].__setitem__('count',2)),
             ('missing-boundary-fiber',lambda r:r.pop()),
             ('duplicate-boundary-fiber',lambda r:r.append(r[0])),
             ('wrong-retained-dimension',lambda r:r[0].__setitem__('boundary_n',3)),
             ('untyped-fiber-count',lambda r:r[0].__setitem__('count',True)),
             ('untyped-division-flag',lambda r:r[0].__setitem__('division',0))]
    rejected=[]
    for name,mutate in changes:
        changed=copy.deepcopy(records);mutate(changed)
        try:check_fibers(changed)
        except (AssertionError,KeyError,IndexError,TypeError,ValueError):rejected.append(name)
        else:raise AssertionError('fiber corruption accepted: '+name)
    return rejected


def check_counters(output):
    records = [json.loads(line) for line in output.splitlines()]
    wanted = [('half',4,[0,5,6]),('full',5,[0,9,10]),('xor',3,[0,5,6]),
              ('and',3,[1,2,7]),('or',3,[0,5,6])]
    if [(r['name'],r['n'],r['triple']) for r in records] != wanted:
        raise AssertionError('missing or changed obstruction inventory')
    for r in records:
        if type(r['n']) is not int or type(r['majority']) is not int or type(r['accepted']) is not bool:
            raise AssertionError('strict typed counterexample required')
        expected = [truth(r['name'], u) for u in range(2**r['n'])]
        if r['truth'] != expected or any(type(b) is not bool for b in r['truth']):
            raise AssertionError('ordinary boundary relation differs')
        a, b, c = r['triple']
        if any(type(v) is not int for v in (a,b,c)) or not all(expected[u] for u in (a,b,c)):
            raise AssertionError('three actual positive boundaries required')
        if r['majority'] != majority(a,b,c) or r['accepted'] or expected[r['majority']]:
            raise AssertionError('counterexample majority must be rejected')
    return records


def reject_corruptions(output):
    records = json.loads('['+','.join(output.splitlines())+']')
    changes = [
        ('wrong-boundary-truth',lambda r:r[0]['truth'].__setitem__(0,False)),
        ('wrong-majority-world',lambda r:r[0].__setitem__('majority',0)),
        ('accepted-majority',lambda r:r[0].__setitem__('accepted',True)),
        ('invalid-positive-source',lambda r:r[0]['triple'].__setitem__(0,1)),
        ('untyped-source-coordinate',lambda r:r[0]['triple'].__setitem__(0,False)),
        ('untyped-dimension',lambda r:r[0].__setitem__('n',True)),
        ('missing-obstruction',lambda r:r.pop()),
        ('duplicate-obstruction',lambda r:r.append(r[0])),
    ]
    rejected = []
    for name, mutate in changes:
        changed = copy.deepcopy(records)
        mutate(changed)
        try:
            check_counters('\n'.join(json.dumps(r) for r in changed))
        except (AssertionError,KeyError,IndexError,TypeError,ValueError):
            rejected.append(name)
        else:
            raise AssertionError('accepted deliberate corruption: '+name)
    return rejected


def finite_check(output):
    records = check_counters(output)
    # Independent complete small relations: test closure against the maximal
    # conjunction of all implicates of width <=2. This finite converse is not
    # asserted as a universal theorem in the Lean source.
    relation_profiles = relation_triples = raw_rows = row_triples = 0
    closed_counts = {}
    for n in range(4):
        worlds = range(2**n)
        literals = tuple(range(1,n+1))+tuple(range(-n,0))
        rows = [r for width in range(3) for r in product(literals,repeat=width)]
        holds = lambda row,u: any(bool(u >> (abs(l)-1) & 1) == (l > 0) for l in row)
        tables = [tuple(holds(row,u) for u in worlds) for row in rows]
        for table in tables:
            for a,b,c in product(worlds,repeat=3):
                if table[a] and table[b] and table[c] and not table[majority(a,b,c)]:
                    raise AssertionError('binary clause closure failed')
                row_triples += 1
        closed_counts[n] = 0
        for mask in range(2**(2**n)):
            table = tuple(bool(mask >> u & 1) for u in worlds)
            closed = True
            for a,b,c in product(worlds,repeat=3):
                closed &= not (table[a] and table[b] and table[c]) or table[majority(a,b,c)]
                relation_triples += 1
            implicates = [row for row in tables if all(not good or row[u] for u,good in enumerate(table))]
            defined = tuple(all(row[u] for row in implicates) for u in worlds)
            if closed != (defined == table):
                raise AssertionError('finite bijunctive characterization failed')
            closed_counts[n] += closed
            relation_profiles += 1
        raw_rows += len(rows)
    return dict(counterexamples=len(records),boundary_worlds=sum(2**r['n'] for r in records),
                relation_profiles=relation_profiles,relation_triples=relation_triples,
                raw_rows=raw_rows,row_triples=row_triples,closed_relation_counts=closed_counts)


def main():
    memory = limit_memory(1000)
    started = time.monotonic()
    formal = json.loads((ROOT/'formal/verification.json').read_text(encoding='utf-8'))
    if not formal['successful'] or not all((ROOT/p).is_file() and hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h
                                         for p,h in formal['sha256'].items()):
        raise AssertionError('canonical dependencies must have a current successful audit')
    source_path = ROOT/'formal/NPFormal/MajorityClosure.lean'
    source = source_path.read_text(encoding='utf-8')
    if re.search(r'\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|partial)\b|\bdecide\s+\+native',source,re.M):
        raise AssertionError('unreviewed proof escape')
    names = ['NPFormal.MajorityClosure.'+s for s in re.findall(r'^(?:def|abbrev|theorem) (\w+)',source,re.M)]
    pin = (ROOT/'formal/lean-toolchain').read_text(encoding='utf-8').strip()
    binary = Path(os.environ.get('ELAN_HOME',Path.home()/'.elan'))/'toolchains'/pin.replace('/','--').replace(':','---')/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    env = dict(os.environ,LEAN_PATH=str(ROOT/'formal/.lake/build/lib/lean'))
    def checked(command, **kwargs):
        result = subprocess.run(command,env=env,text=True,encoding='utf-8',capture_output=True,timeout=120,**kwargs)
        if result.returncode:
            raise RuntimeError(result.stdout+'\n'+result.stderr)
        return result
    audit = checked([str(binary),'--stdin'],input=source+'\n'+'\n'.join('#print axioms '+n for n in names))
    axioms = {}
    for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",audit.stdout):
        used = [x.strip() for x in (m.group(2) or '').split(',') if x.strip()]
        if not set(used) <= {'propext','Classical.choice','Quot.sound'}:
            raise AssertionError(m.group(0))
        axioms[m.group(1)] = used
    if len(names) != len(set(names)) or set(names) != set(axioms):
        raise AssertionError('incomplete axiom audit')
    with tempfile.NamedTemporaryFile(mode='w',encoding='utf-8',suffix='.lean',prefix='.majority-',dir=HERE,delete=False) as stream:
        fixture = Path(stream.name).resolve()
        if fixture.parent != HERE.resolve():
            raise AssertionError('unsafe temporary fixture location')
        stream.write('import Lean.Data.Json\nimport NPFormal.HalfAdderCell\nimport NPFormal.BooleanCells\n'+source+'\n'+FIXTURE)
    try:
        run = checked([str(binary),'--run',str(fixture)])
        records=[json.loads(line) for line in run.stdout.splitlines()]
        counter_output='\n'.join(json.dumps(r) for r in records if 'fiber_name' not in r)
        fibers=[r for r in records if 'fiber_name' in r]
        stats = finite_check(counter_output)
        rejected = reject_corruptions(counter_output)
        fiber_stats=check_fibers(fibers)
        fiber_rejected=reject_fiber_corruptions(fibers)
    finally:
        fixture.unlink()
    checked([str(binary),str(HERE/'MajorityClosure.lean')])
    files = [source_path,HERE/'MajorityClosure.lean',Path(__file__).resolve(),HERE/'README.md',ROOT/'formal/verification.json',ROOT/'circuits.py']
    report = dict(successful=True,production_admission=True,canonical_verification='formal/verification.json',
        scope='Universal majority closure of arbitrary raw width-at-most-two CNF and every coordinate projection, with an arbitrary target coordinate type and no helper-count bound. Explicit half/full-adder and XOR/AND/OR retained-boundary obstructions hold already at decision/existence level. An actual complete-domain fiber-count adapter proves every positive exact/uniform contract implies that decision contract, with a q=0 counterexample. Actual emitter exact/tagged upper fibers are independently checked on every boundary; The existing coded FormulaValid contract also transports through explicit complete-world and codec compatibility premises; The canonical CellWidths/CellWidthCodecs modules separately prove universal matching-upper fibers and concrete adder catalogue instantiations; this focused report audits the generic obstruction module. Nonlocal codecs, contextual aliases/constant restrictions and unrestricted reductions are outside the result.',
        novelty='Established bijunctive closure property; no mathematical novelty claim. Canonical proof admission is recorded in formal/verification.json; comparison with prior formal libraries remains unestablished.',
        audited_declarations=axioms,axiom_log=audit.stdout,finite_checks=stats,rejected_corruptions=rejected,
        ordinary_fiber_checks=fiber_stats,fiber_rejected_corruptions=fiber_rejected,
        memory=memory,peak_job_commit_bytes=peak_memory(),elapsed_seconds=time.monotonic()-started,
        temporary_fixture_removed=True,sha256={str(p.relative_to(ROOT.parent)).replace('\\','/'):hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
    (HERE/'verification.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k not in ('audited_declarations','axiom_log','sha256')},indent=2))
    print('Audited declarations:',len(axioms))


if __name__ == '__main__':
    main()
