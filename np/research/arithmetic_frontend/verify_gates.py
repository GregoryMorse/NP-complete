"""Standalone kernel/finite audit of the next fresh-gate proof layer."""
from itertools import product
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
from np.circuits import CircuitCNF
from np.optimality.memory import limit_memory,peak_memory


FIXTURES=r'''
open Lean NPFormal NPFormal.Research.FunctionalGates
def testValues (n u : Nat) : Fin n → Bool := fun i => u/2^i.val%2==1
def testCodes {n : Nat} (w : Fin n → Bool) : List Bool := (List.finRange n).map w
def signedCode {n : Nat} (l : NPFormal.Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)
def emitGate {n : Nat} (kind : String) (a b : Int) (op : Op n) : IO Unit := do
  let f := output op
  let e := ordinaryWitnesses op
  let mut sources : Array Json := #[]
  let mut targets : Array Json := #[]
  for u in List.range (2^n) do
    let w := testValues n u
    let image := e.encode w
    sources := sources.push (Json.mkObj [("u",toJson u),("image",toJson (testCodes image.val)),
      ("source_back",toJson (testCodes (e.decode image)))])
  for u in List.range (2^f.n) do
    let w := testValues f.n u
    let _ : Decidable (f.Satisfied w) := decidable_of_iff
      (f.clauses.all (fun c => c.any (fun l => l.eval w))=true) (PalomarBridge.satisfied_iff_all f w).symm
    let mut item := [("u",toJson u),("accepted",toJson (decide (f.Satisfied w)))]
    if accepted : f.Satisfied w then
      let target : Solutions satProblem f := ⟨w,accepted⟩
      let source := e.decode target
      item := item++[("decoded",toJson (testCodes source)),("target_back",toJson (testCodes (e.encode source).val))]
    targets := targets.push (Json.mkObj item)
  IO.println (Json.mkObj [("n",toJson n),("kind",toJson kind),("a",toJson a),("b",toJson b),
    ("target_n",toJson f.n),("clauses",toJson (f.clauses.map (List.map signedCode))),
    ("M",toJson (clauses op)),("L",toJson (occurrences op)),
    ("sources",Json.arr sources),("targets",Json.arr targets)]).compress
def gateMain : IO Unit := do
  for n in List.range 4 do
    emitGate "false" 0 0 (Op.falseValue (n:=n))
    for i in List.finRange n do
      for j in List.finRange n do
        for sa in [false,true] do
          for sb in [false,true] do
            let a : GadgetSubstitution.Signed (Fin n) := ⟨i,sa⟩
            let b : GadgetSubstitution.Signed (Fin n) := ⟨j,sb⟩
            let x := if sa then Int.ofNat (i.val+1) else -Int.ofNat (i.val+1)
            let y := if sb then Int.ofNat (j.val+1) else -Int.ofNat (j.val+1)
            emitGate "and" x y (.conj a b)
            emitGate "or" x y (.disj a b)
            emitGate "xor" x y (.xor a b)
'''

PROGRAM_FIXTURES=r'''
def emitProgram {n k : Nat} (name : String) (p : Program n k)
    (assertions : GadgetSubstitution.Formula (Fin (n+k)))
    (kind : String := "program") (extra : List (String × Json) := []) : IO Unit := do
  let predicate := fun w => GadgetSubstitution.evaluate .cnf assertions (programEval p w)=true
  let f := assertedOutput p assertions
  let e := assertedWitnesses p assertions predicate (fun _ => Iff.rfl)
  let mut sources : Array Json := #[]
  let mut targets : Array Json := #[]
  for u in List.range (2^n) do
    let w := testValues n u
    let accepted := GadgetSubstitution.evaluate .cnf assertions (programEval p w)
    let mut item := [("u",toJson u),("accepted",toJson accepted),
      ("evaluation",toJson (testCodes (programEval p w)))]
    if valid : GadgetSubstitution.evaluate .cnf assertions (programEval p w)=true then
      let source : {w // predicate w} := ⟨w,valid⟩
      let target := e.encode source
      item := item++[("image",toJson (testCodes target.val)),("source_back",toJson (testCodes (e.decode target).val))]
    sources := sources.push (Json.mkObj item)
  for u in List.range (2^f.n) do
    let w := testValues f.n u
    let _ : Decidable (f.Satisfied w) := decidable_of_iff
      (f.clauses.all (fun c => c.any (fun l => l.eval w))=true) (PalomarBridge.satisfied_iff_all f w).symm
    let mut item := [("u",toJson u),("accepted",toJson (decide (f.Satisfied w)))]
    if accepted : f.Satisfied w then
      let target : Solutions satProblem f := ⟨w,accepted⟩
      let source := e.decode target
      item := item++[("decoded",toJson (testCodes source.val)),("target_back",toJson (testCodes (e.encode source).val))]
    targets := targets.push (Json.mkObj item)
  IO.println (Json.mkObj ([("kind",toJson kind),("name",toJson name),("n",toJson n),("helpers",toJson k),
    ("target_n",toJson f.n),("clauses",toJson (f.clauses.map (List.map signedCode))),
    ("M",toJson (programClauses p+assertions.length)),
    ("L",toJson (programOccurrences p+(assertions.map List.length).sum)),
    ("sources",Json.arr sources),("targets",Json.arr targets)]++extra)).compress

def adderMain : IO Unit := do
  for n in [1,2,3] do
    for i in List.finRange n do
      for j in List.finRange n do
        for k in List.finRange n do
          for sa in [false,true] do
            for sb in [false,true] do
              for sc in [false,true] do
                let a : GadgetSubstitution.Signed (Fin n) := ⟨i,sa⟩
                let b : GadgetSubstitution.Signed (Fin n) := ⟨j,sb⟩
                let c : GadgetSubstitution.Signed (Fin n) := ⟨k,sc⟩
                let x := if sa then Int.ofNat (i.val+1) else -Int.ofNat (i.val+1)
                let y := if sb then Int.ofNat (j.val+1) else -Int.ofNat (j.val+1)
                let z := if sc then Int.ofNat (k.val+1) else -Int.ofNat (k.val+1)
                emitProgram "full-adder" (fullAdder a b c) [] "adder"
                  [("a",toJson x),("b",toJson y),("c",toJson z)]

def wordMain : IO Unit := do
  for width in List.range 5 do
    for a in List.range (2^width) do
      for b in List.range (2^width) do
        for carry in [false,true] do
          let result := ripple (BitVec.ofNat width a) (BitVec.ofNat width b) carry
          IO.println (Json.mkObj [("kind",toJson "word"),("width",toJson width),
            ("a",toJson a),("b",toJson b),("input_carry",toJson carry),
            ("sum",toJson result.snd.toNat),("carry",toJson result.fst)]).compress

def chainXor : Program 2 1 := .snoc .nil (.xor ⟨⟨0,by decide⟩,true⟩ ⟨⟨1,by decide⟩,true⟩)
def chainAnd : Program 2 2 := .snoc chainXor (.conj ⟨⟨0,by decide⟩,true⟩ ⟨⟨2,by decide⟩,true⟩)
def chainOr : Program 2 3 := .snoc chainAnd (.disj ⟨⟨3,by decide⟩,true⟩ ⟨⟨1,by decide⟩,false⟩)
def aliasFalse : Program 3 1 := .snoc .nil .falseValue
def aliasXor : Program 3 2 := .snoc aliasFalse (.xor ⟨⟨0,by decide⟩,true⟩ ⟨⟨0,by decide⟩,false⟩)
def aliasAnd : Program 3 3 := .snoc aliasXor (.conj ⟨⟨4,by decide⟩,true⟩ ⟨⟨3,by decide⟩,false⟩)

def main : IO Unit := do
  gateMain
  adderMain
  wordMain
  emitProgram "empty" (Program.nil (n:=0)) []
  emitProgram "free3" (Program.nil (n:=3)) []
  emitProgram "false0" (Program.snoc (Program.nil (n:=0)) .falseValue) []
  emitProgram "empty-false" (Program.nil (n:=0)) [[]]
  emitProgram "false-assert" (Program.snoc (Program.nil (n:=0)) .falseValue) [[⟨⟨0,by decide⟩,true⟩]]
  emitProgram "xor" chainXor []
  emitProgram "and" chainAnd []
  emitProgram "or" chainOr []
  emitProgram "or-assert" chainOr [[⟨⟨4,by decide⟩,true⟩]]
  emitProgram "alias" aliasAnd []
  emitProgram "alias-assert" aliasAnd [[⟨⟨5,by decide⟩,true⟩]]
  emitProgram "unused-assert" aliasAnd [[⟨⟨1,by decide⟩,true⟩]]
'''


def word(value,n):
    if not isinstance(value,list) or len(value)!=n or any(type(x) is not bool for x in value):
        raise AssertionError('strict complete Boolean word required')
    return tuple(value)


def bits(n,u):return tuple(bool(u>>i&1) for i in range(n))


def check(rows):
    expected={(n,'false',0,0) for n in range(4)}
    expected.update((n,kind,a,b) for n in range(4) for kind in ('and','or','xor')
        for a in tuple(range(1,n+1))+tuple(range(-n,0)) for b in tuple(range(1,n+1))+tuple(range(-n,0)))
    seen=set();stats=dict(profiles=0,source_valuations=0,target_valuations=0,models=0,source_inverses=0,target_inverses=0)
    for row in rows:
        if any(type(row[k]) is not int for k in ('n','a','b','target_n','M','L')):
            raise AssertionError('strict integer gate coordinates required')
        n,kind,a,b=(row[k] for k in ('n','kind','a','b'));key=n,kind,a,b
        if key not in expected or key in seen:raise AssertionError('complete nonduplicate gate inventory required')
        seen.add(key)
        circuit=CircuitCNF(n,constant=kind=='false')
        if kind=='and':circuit.and_gate(a,b)
        elif kind=='or':circuit.or_gate((a,b))
        elif kind=='xor':circuit.xor_gate(a,b)
        target=circuit.finish()
        if any(any(type(lit) is not int for lit in clause) for clause in row['clauses']):
            raise AssertionError('strict signed integer clauses required')
        if (row['target_n'],tuple(map(tuple,row['clauses'])),row['M'],row['L'])!=(n+1,target.clauses,len(target.clauses),target.size.literals):
            raise AssertionError('actual gate clauses/complete size vector differs')
        if [r['u'] for r in row['sources']]!=list(range(2**n)) or [r['u'] for r in row['targets']]!=list(range(2**(n+1))):
            raise AssertionError('complete ordinary source/target worlds required')
        images=set();models=set()
        for value in row['sources']:
            if type(value['u']) is not int:raise AssertionError('strict source index required')
            source=bits(n,value['u']);image=word(value['image'],n+1)
            if image!=circuit.evaluate(source) or not target.accepts(image) or word(value['source_back'],n)!=source or image[:n]!=source:
                raise AssertionError('source model image/inverse differs')
            images.add(image)
        for value in row['targets']:
            if type(value['u']) is not int or type(value['accepted']) is not bool:raise AssertionError('strict target truth record required')
            w=bits(n+1,value['u']);accepted=target.accepts(w)
            if value['accepted']!=accepted:raise AssertionError('ordinary target truth differs')
            if accepted:
                source=word(value['decoded'],n)
                if source!=w[:n] or word(value['target_back'],n+1)!=w or circuit.evaluate(source)!=w:
                    raise AssertionError('target model decode/inverse differs')
                models.add(w)
        if models!=images or len(models)!=2**n:raise AssertionError('fresh functional gate count differs')
        stats['profiles']+=1;stats['source_valuations']+=2**n;stats['target_valuations']+=2**(n+1)
        stats['models']+=len(models);stats['source_inverses']+=len(images);stats['target_inverses']+=len(models)
    if seen!=expected:raise AssertionError('missing signed/aliased/empty-domain gate profile')
    return stats


def guards(rows):
    index=next(i for i,r in enumerate(rows) if r['n']==2 and r['kind']=='and' and r['a']==1 and r['b']==2)
    free=next(i for i,r in enumerate(rows) if r['n']==3 and r['kind']=='false')
    mutations=[('missing-empty-domain',lambda rs:rs.pop(0)),
        ('wrong-declared-size',lambda rs:rs[index].__setitem__('target_n',2)),
        ('wrong-clause-sign',lambda rs:rs[index]['clauses'][0].__setitem__(0,1)),
        ('wrong-clause-cost',lambda rs:rs[index].__setitem__('M',1)),
        ('wrong-occurrence-cost',lambda rs:rs[index].__setitem__('L',6)),
        ('missing-signed-alias-profile',lambda rs:rs.pop(index)),
        ('wrong-source-helper',lambda rs:rs[index]['sources'][0]['image'].__setitem__(2,True)),
        ('wrong-source-inverse',lambda rs:rs[index]['sources'][0]['source_back'].__setitem__(0,True)),
        ('wrong-target-truth',lambda rs:rs[index]['targets'][0].__setitem__('accepted',False)),
        ('wrong-target-inverse',lambda rs:rs[index]['targets'][0]['target_back'].__setitem__(0,True)),
        ('omitted-target-world',lambda rs:rs[index]['targets'].pop()),
        ('lost-unused-source-coordinate',lambda rs:rs[free]['sources'][0]['image'].pop())]
    rejected=[]
    for name,mutate in mutations:
        changed=json.loads(json.dumps(rows));before=json.dumps(changed);mutate(changed)
        if before==json.dumps(changed):raise AssertionError('no-op mutation '+name)
        try:check(changed)
        except (AssertionError,KeyError,IndexError,TypeError,ValueError):rejected.append(name)
        else:raise AssertionError('gate checker accepted mutation '+name)
    return rejected


def check_programs(rows):
    expected={'empty','free3','false0','empty-false','false-assert','xor','and','or','or-assert','alias','alias-assert','unused-assert'}
    seen=set();stats=dict(profiles=0,source_valuations=0,target_valuations=0,source_models=0,target_models=0,source_inverses=0,target_inverses=0)
    for row in rows:
        name=row['name']
        if name not in expected or name in seen:raise AssertionError('complete program inventory required')
        seen.add(name)
        n=3 if name in ('free3','alias','alias-assert','unused-assert') else 2 if name in ('xor','and','or','or-assert') else 0
        c=CircuitCNF(n,constant=name in ('false0','false-assert','alias','alias-assert','unused-assert'))
        if name in ('xor','and','or','or-assert'):
            x=c.xor_gate(1,2)
            if name!='xor':y=c.and_gate(1,x)
            if name in ('or','or-assert'):c.or_gate((y,-2))
        if name in ('alias','alias-assert','unused-assert'):
            x=c.xor_gate(1,-1);c.and_gate(x,-c.false)
        if name=='empty-false':c.clause(())
        if name=='false-assert':c.clause((1,))
        if name=='or-assert':c.clause((5,))
        if name=='alias-assert':c.clause((6,))
        if name=='unused-assert':c.clause((2,))
        target=c.finish()
        if any(type(row[k]) is not int for k in ('n','helpers','target_n','M','L')):
            raise AssertionError('strict program size coordinates required')
        if (row['n'],row['helpers'],row['target_n'],tuple(map(tuple,row['clauses'])),row['M'],row['L'])!=(n,target.nvars-n,target.nvars,target.clauses,len(target.clauses),target.size.literals):
            raise AssertionError('actual sequential program/parameter vector differs')
        if [v['u'] for v in row['sources']]!=list(range(2**n)) or [v['u'] for v in row['targets']]!=list(range(2**target.nvars)):
            raise AssertionError('complete program world inventories required')
        sources=set();images=set();targets=set()
        for value in row['sources']:
            if type(value['u']) is not int or type(value['accepted']) is not bool:raise AssertionError('strict program source record required')
            w=bits(n,value['u'])
            accepted=(False if name in ('empty-false','false-assert') else not w[1] if name=='or-assert' else w[1] if name=='unused-assert' else True)
            if value['accepted']!=accepted or word(value['evaluation'],target.nvars)!=c.evaluate(w):
                raise AssertionError('operational program/source predicate differs')
            if accepted:
                image=word(value['image'],target.nvars)
                if image!=c.evaluate(w) or not target.accepts(image) or word(value['source_back'],n)!=w:
                    raise AssertionError('asserted-program source image/inverse differs')
                sources.add(w);images.add(image)
        for value in row['targets']:
            if type(value['u']) is not int or type(value['accepted']) is not bool:raise AssertionError('strict program target record required')
            w=bits(target.nvars,value['u']);accepted=target.accepts(w)
            if value['accepted']!=accepted:raise AssertionError('program target truth differs')
            if accepted:
                source=word(value['decoded'],n)
                if source not in sources or source!=w[:n] or word(value['target_back'],target.nvars)!=w or c.evaluate(source)!=w:
                    raise AssertionError('asserted-program target inverse differs')
                targets.add(w)
        if images!=targets or len(sources)!=len(targets):raise AssertionError('program ordinary counts differ')
        stats['profiles']+=1;stats['source_valuations']+=2**n;stats['target_valuations']+=2**target.nvars
        for field,value in (('source_models',len(sources)),('target_models',len(targets)),('source_inverses',len(images)),('target_inverses',len(targets))):stats[field]+=value
    if seen!=expected:raise AssertionError('missing sequential program boundary')
    return stats


def program_guards(rows):
    positions={r['name']:i for i,r in enumerate(rows)};p=positions
    mutations=[('missing-empty-program',lambda rs:rs.pop(p['empty'])),
        ('wrong-program-helper-count',lambda rs:rs[p['or']].__setitem__('helpers',2)),
        ('wrong-program-size',lambda rs:rs[p['or']].__setitem__('L',1)),
        ('wrong-program-gate-row',lambda rs:rs[p['or']]['clauses'][0].__setitem__(0,-1)),
        ('wrong-program-operational-value',lambda rs:rs[p['or']]['sources'][0]['evaluation'].__setitem__(4,False)),
        ('wrong-asserted-source-predicate',lambda rs:rs[p['or-assert']]['sources'][0].__setitem__('accepted',False)),
        ('wrong-program-source-inverse',lambda rs:rs[p['or']]['sources'][0]['source_back'].__setitem__(0,True)),
        ('wrong-program-target-inverse',lambda rs:rs[p['or']]['targets'][16]['decoded'].__setitem__(0,True)),
        ('omitted-program-target-world',lambda rs:rs[p['alias']]['targets'].pop()),
        ('false-node-confused-with-false-formula',lambda rs:rs[p['false0']]['sources'][0].__setitem__('accepted',False))]
    rejected=[]
    for name,mutate in mutations:
        changed=json.loads(json.dumps(rows));before=json.dumps(changed);mutate(changed)
        if before==json.dumps(changed):raise AssertionError('no-op mutation '+name)
        try:check_programs(changed)
        except (AssertionError,KeyError,IndexError,TypeError,ValueError):rejected.append(name)
        else:raise AssertionError('program checker accepted mutation '+name)
    return rejected


def check_adders(rows):
    expected={(n,a,b,c) for n in (1,2,3) for a,b,c in product(tuple(range(1,n+1))+tuple(range(-n,0)),repeat=3)}
    seen=set();stats=dict(profiles=0,source_valuations=0,target_valuations=0,source_models=0,target_models=0,source_inverses=0,target_inverses=0,bit_identities=0)
    for row in rows:
        if any(type(row[k]) is not int for k in ('n','a','b','c','helpers','target_n','M','L')):
            raise AssertionError('strict full-adder coordinates required')
        n,a,b,carry=(row[k] for k in ('n','a','b','c'));key=n,a,b,carry
        if key not in expected or key in seen:raise AssertionError('complete signed/aliased full-adder inventory required')
        seen.add(key)
        circuit=CircuitCNF(n,constant=False)
        parity=circuit.xor_gate(a,b);out=circuit.xor_gate(parity,carry)
        generated=circuit.and_gate(a,b);propagated=circuit.and_gate(parity,carry)
        last=circuit.or_gate((generated,propagated));target=circuit.finish()
        if any(any(type(lit) is not int for lit in clause) for clause in row['clauses']):
            raise AssertionError('strict full-adder clause literals required')
        if (row['helpers'],row['target_n'],tuple(map(tuple,row['clauses'])),row['M'],row['L'])!=(5,n+5,target.clauses,17,45):
            raise AssertionError('actual full-adder circuit/cost differs')
        if [v['u'] for v in row['sources']]!=list(range(2**n)) or [v['u'] for v in row['targets']]!=list(range(2**(n+5))):
            raise AssertionError('complete full-adder world inventories required')
        images=set();models=set()
        for value in row['sources']:
            if type(value['u']) is not int or value['accepted'] is not True:
                raise AssertionError('strict unrestricted full-adder source record required')
            w=bits(n,value['u']);image=word(value['image'],n+5)
            if image!=circuit.evaluate(w) or word(value['evaluation'],n+5)!=image or not target.accepts(image) or word(value['source_back'],n)!=w:
                raise AssertionError('full-adder source image/inverse differs')
            total=sum(w[abs(lit)-1]==(lit>0) for lit in (a,b,carry))
            if (image[out-1],image[last-1])!=(bool(total%2),bool(total//2)):
                raise AssertionError('ordinary numeric full-adder identity differs')
            images.add(image)
        for value in row['targets']:
            if type(value['u']) is not int or type(value['accepted']) is not bool:
                raise AssertionError('strict full-adder target truth record required')
            w=bits(n+5,value['u']);accepted=target.accepts(w)
            if value['accepted']!=accepted:raise AssertionError('full-adder target truth differs')
            if accepted:
                source=word(value['decoded'],n)
                if source!=w[:n] or word(value['target_back'],n+5)!=w or circuit.evaluate(source)!=w:
                    raise AssertionError('full-adder target inverse differs')
                models.add(w)
        if models!=images or len(models)!=2**n:raise AssertionError('full-adder exact count differs')
        stats['profiles']+=1;stats['source_valuations']+=2**n;stats['target_valuations']+=2**(n+5)
        for field in ('source_models','target_models','source_inverses','target_inverses','bit_identities'):stats[field]+=2**n
    if seen!=expected:raise AssertionError('missing full-adder sign/alias/unused-coordinate boundary')
    return stats


def adder_guards(rows):
    i=next(i for i,r in enumerate(rows) if (r['n'],r['a'],r['b'],r['c'])==(3,1,2,3))
    accepted=next(j for j,v in enumerate(rows[i]['targets']) if v['accepted'])
    mutations=[('missing-signed-alias-adder',lambda rs:rs.pop(0)),
        ('wrong-adder-helper-count',lambda rs:rs[i].__setitem__('helpers',4)),
        ('wrong-adder-clause-cost',lambda rs:rs[i].__setitem__('M',16)),
        ('wrong-adder-occurrence-cost',lambda rs:rs[i].__setitem__('L',44)),
        ('wrong-adder-gate-row',lambda rs:rs[i]['clauses'][0].__setitem__(0,-1)),
        ('wrong-adder-sum-coordinate',lambda rs:rs[i]['sources'][0]['image'].__setitem__(4,True)),
        ('wrong-adder-carry-coordinate',lambda rs:rs[i]['sources'][0]['image'].__setitem__(7,True)),
        ('wrong-adder-source-inverse',lambda rs:rs[i]['sources'][0]['source_back'].__setitem__(0,True)),
        ('wrong-adder-target-truth',lambda rs:rs[i]['targets'][accepted].__setitem__('accepted',False)),
        ('wrong-adder-target-inverse',lambda rs:rs[i]['targets'][accepted]['decoded'].__setitem__(0,True)),
        ('omitted-adder-target-world',lambda rs:rs[i]['targets'].pop())]
    rejected=[]
    for name,mutate in mutations:
        changed=json.loads(json.dumps(rows));before=json.dumps(changed);mutate(changed)
        if before==json.dumps(changed):raise AssertionError('no-op mutation '+name)
        try:check_adders(changed)
        except (AssertionError,KeyError,IndexError,TypeError,ValueError):rejected.append(name)
        else:raise AssertionError('full-adder checker accepted mutation '+name)
    return rejected


def check_words(rows):
    expected={(w,a,b,c) for w in range(5) for a in range(2**w) for b in range(2**w) for c in (False,True)}
    seen=set();stats=dict(profiles=0,zero_width_profiles=0,overflow_profiles=0,no_overflow_profiles=0,native_source_images=0)
    circuits={}
    for width in range(5):
        circuit=CircuitCNF(2*width)
        out=circuit.add_words(tuple(range(1,width+1)),tuple(range(width+1,2*width+1)),encoding="gates")
        circuits[width]=circuit,out,circuit.finish()
    for row in rows:
        if any(type(row[k]) is not int for k in ('width','a','b','sum')) or any(type(row[k]) is not bool for k in ('input_carry','carry')):
            raise AssertionError('strict word coordinates required')
        width,a,b,c=(row[k] for k in ('width','a','b','input_carry'));key=width,a,b,c
        if key not in expected or key in seen:raise AssertionError('complete nonduplicate bounded word inventory required')
        seen.add(key);total=a+b+int(c);base=2**width
        if row['sum']!=total%base or row['carry']!=(total>=base) or row['sum']+int(row['carry'])*base!=total:
            raise AssertionError('whole-word modular/carry/integer identity differs')
        if not c:
            circuit,out,target=circuits[width];source=bits(width,a)+bits(width,b)
            image=circuit.evaluate(source)
            native_sum=sum(int(image[lit-1])*2**i for i,lit in enumerate(out))
            final_carry=image[-1] if width else image[circuit.false-1]
            if (native_sum,final_carry)!=(row['sum'],row['carry']) or not target.accepts(image):
                raise AssertionError('actual Python word emitter disagrees with Lean recurrence')
            if (target.nvars,len(target.clauses),target.size.literals)!=(7*width+1,17*width+1,45*width+1):
                raise AssertionError('actual Python word cost differs')
            stats['native_source_images']+=1
        stats['profiles']+=1;stats['zero_width_profiles']+=int(width==0)
        stats['overflow_profiles' if total>=base else 'no_overflow_profiles']+=1
    if seen!=expected:raise AssertionError('missing zero-width/overflow word boundary')
    return stats


def word_guards(rows):
    i=next(i for i,r in enumerate(rows) if (r['width'],r['a'],r['b'],r['input_carry'])==(3,7,1,False))
    mutations=[('omitted-zero-width-word',lambda rs:rs.pop(0)),
        ('duplicate-word-profile',lambda rs:rs.append(rs[0])),
        ('wrong-overflow-sum',lambda rs:rs[i].__setitem__('sum',1)),
        ('wrong-final-carry',lambda rs:rs[i].__setitem__('carry',False)),
        ('wrong-word-width',lambda rs:rs[i].__setitem__('width',2)),
        ('untyped-word-carry',lambda rs:rs[i].__setitem__('carry',1)),
        ('wrong-zero-width-carry',lambda rs:rs[1].__setitem__('carry',False))]
    rejected=[]
    for name,mutate in mutations:
        changed=json.loads(json.dumps(rows));before=json.dumps(changed);mutate(changed)
        if before==json.dumps(changed):raise AssertionError('no-op mutation '+name)
        try:check_words(changed)
        except (AssertionError,KeyError,IndexError,TypeError,ValueError):rejected.append(name)
        else:raise AssertionError('word checker accepted mutation '+name)
    return rejected


def check_native_word_targets():
    stats=dict(widths=0,source_valuations=0,target_valuations=0,source_models=0,target_models=0,source_inverses=0,target_inverses=0)
    for width in range(3):
        circuit=CircuitCNF(2*width)
        circuit.add_words(tuple(range(1,width+1)),tuple(range(width+1,2*width+1)),encoding="gates")
        target=circuit.finish();images={circuit.evaluate(bits(2*width,u)) for u in range(2**(2*width))};models=set()
        for image in images:
            if not target.accepts(image) or circuit.evaluate(image[:2*width])!=image:raise AssertionError('word source inverse failed')
        for u in range(2**target.nvars):
            w=bits(target.nvars,u)
            if target.accepts(w):
                if circuit.evaluate(w[:2*width])!=w:raise AssertionError('word target inverse failed')
                models.add(w)
        if models!=images or len(models)!=2**(2*width):raise AssertionError('native whole-word counts differ')
        stats['widths']+=1;stats['source_valuations']+=2**(2*width);stats['target_valuations']+=2**target.nvars
        for key in ('source_models','target_models','source_inverses','target_inverses'):stats[key]+=len(models)
    return stats


def main():
    limit_memory(1100);started=time.monotonic();sys.stdout.reconfigure(encoding='utf-8')
    source_path=HERE/'FunctionalGates.lean';source=source_path.read_text(encoding='utf-8')
    if re.search(r'\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|partial)\b|\bdecide\s+\+native',source,re.M):
        raise AssertionError('unreviewed proof escape')
    pin=(ROOT/'formal/lean-toolchain').read_text(encoding='utf-8').strip()
    binary=Path(os.environ.get('ELAN_HOME',Path.home()/'.elan'))/'toolchains'/pin.replace('/','--').replace(':','---')/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    env=dict(os.environ,LEAN_PATH=str(ROOT/'formal/.lake/build/lib/lean'))
    names=['NPFormal.Research.FunctionalGates.'+n for n in re.findall(r'^(?:@\[[^\n]*\]\s*)?(?:def|theorem) ([\w.]+)',source,re.M)]
    names += ['NPFormal.Research.FunctionalGates.Op'+suffix for suffix in ('','.falseValue','.conj','.disj','.xor')]
    names += ['NPFormal.Research.FunctionalGates.Program'+suffix for suffix in ('','.nil','.snoc')]
    audit=source+'\n'+'\n'.join('#print axioms '+n for n in names)+'\n'
    run=subprocess.run([str(binary),'--stdin'],input=audit,env=env,text=True,encoding='utf-8',capture_output=True,timeout=120)
    if run.returncode:raise RuntimeError(run.stdout+run.stderr)
    axioms={}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",run.stdout):
        used=[a.strip() for a in (match.group(2) or '').split(',') if a.strip()]
        if not set(used)<={'propext','Classical.choice','Quot.sound'}:raise AssertionError(match.group(0))
        axioms[match.group(1)]=used
    if set(names)!=set(axioms) or len(names)!=len(set(names)):raise AssertionError('incomplete axiom audit')
    work=Path(tempfile.mkdtemp(prefix='.gates-',dir=HERE)).resolve()
    if work.parent!=HERE.resolve():raise AssertionError('unexpected temporary proof directory')
    fixture=work/'Fixture.lean'
    try:
        fixture.write_text('import Lean.Data.Json\n'+source+'\n'+FIXTURES+PROGRAM_FIXTURES,encoding='utf-8')
        result=subprocess.run([str(binary),'--run',str(fixture)],cwd=ROOT.parent,env=env,text=True,encoding='utf-8',capture_output=True,timeout=120)
        if result.returncode:raise RuntimeError(result.stdout+result.stderr)
        rows=[json.loads(line) for line in result.stdout.splitlines()]
        gates=[r for r in rows if r['kind'] in ('false','and','or','xor')]
        programs=[r for r in rows if r['kind']=='program'];adders=[r for r in rows if r['kind']=='adder'];words=[r for r in rows if r['kind']=='word']
        if len(gates)+len(programs)+len(adders)+len(words)!=len(rows):raise AssertionError('unrecognized fixture kind')
        stats=check(gates);rejected=guards(gates);program_stats=check_programs(programs);program_rejected=program_guards(programs)
        adder_stats=check_adders(adders);adder_rejected=adder_guards(adders)
        word_stats=check_words(words);word_rejected=word_guards(words);native_word_stats=check_native_word_targets()
    finally:
        fixture.unlink(missing_ok=True);work.rmdir()
    digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    files=(source_path,Path(__file__).resolve(),ROOT/'circuits.py',ROOT/'encodings/cell_inputs.py',ROOT/'formal/verification.json')
    report=dict(successful=True,production_admission=False,scope='Standalone fresh false/AND/OR/XOR gates, sequential programs, assertion transport and exact five-gate full-adder identity/BitVec.adcb bridge: universal ordinary witness/count/size proofs. Functional ripple recurrence reuses core adc_spec for all widths, modular addition, carry, exact integer recovery and explicit no-overflow bounds. Complete small Python gate/program/adder comparisons and word boundary checks are separate evidence. Concrete general circuit-log/whole-word CNF refinement, arithmetic row compilation and solver performance remain open.',
        audited_declarations=axioms,axiom_log=run.stdout,finite_checks=stats,rejected_corruptions=rejected,
        program_checks=program_stats,program_rejected_corruptions=program_rejected,
        adder_checks=adder_stats,adder_rejected_corruptions=adder_rejected,
        word_checks=word_stats,word_rejected_corruptions=word_rejected,native_word_target_checks=native_word_stats,
        hard_memory_bytes=1100000000,peak_job_commit_bytes=peak_memory(),elapsed_seconds=time.monotonic()-started,
        temporary_fixture_removed=True,sha256={str(p.relative_to(ROOT.parent)).replace('\\','/'):digest(p) for p in files})
    (HERE/'gate_verification.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k not in ('audited_declarations','axiom_log','sha256')},indent=2))
    print('Audited gate declarations:',len(axioms))


if __name__=='__main__':main()
