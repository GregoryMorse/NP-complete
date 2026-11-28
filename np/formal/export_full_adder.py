"""Generate complete raw-CNF catalogues and counted full-adder proof traces."""
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent))
from np.optimality.memory import limit_memory,peak_memory
from np.optimality.spec import CNFSpec,semantic_catalog,clause_mask
from np.optimality.witness_cover import certify_exclusion,lean_trace
from export_cover_examples import lookup_tree

OPTIONS=['set_option autoImplicit false','set_option warningAsError true',
    'set_option linter.unusedSimpArgs false','set_option maxRecDepth 100000',
    'set_option maxHeartbeats 100000000','set_option Elab.async false']
OPEN='open GadgetSubstitution TemplateBridge RepresentationChecker'


def relation():
    return tuple(sum((u>>i)&1 for i in range(3))==((u>>3)&1)+2*((u>>4)&1) for u in range(32))


def literal(code):
    return '\u27e8\u27e8'+str(code//2)+',by decide\u27e9,'+str(bool(code%2)).lower()+'\u27e9'


def trace_size(trace):
    if trace[0]=='branch':return 1+sum(trace_size(child) for _,child in trace[1])
    if trace[0]=='cover':return 1+cover_size(trace[1])
    return 1


def cover_size(trace):
    return 1+cover_size(trace[2])+cover_size(trace[3]) if trace[0]=='split' else 1


def main():
    memory=limit_memory(1400);generated={};modules=[];certificates=[];specs={};catalogues={}
    def emit(module,imports,namespace,lines):
        path=HERE/(module.replace('.','/')+'.lean');path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text('\n'.join(['import '+m for m in imports]+OPTIONS+
            ['namespace '+namespace,OPEN]+lines+['end '+namespace])+'\n',encoding='utf-8')
        generated[path.relative_to(HERE).as_posix()]=hashlib.sha256(path.read_bytes()).hexdigest()
        modules.append(module)
    for n in (5,6,7):
        spec=CNFSpec(5,n-5,3,relation());specs[n]=spec
        entries=semantic_catalog(spec);by_mask={mask:i+1 for i,(_,mask) in enumerate(entries)}
        radix=2*n;aliases=[None]*sum(radix**k for k in range(4))
        for size in range(4):
            for codes in product(range(radix),repeat=size):
                row=tuple((c//2+1)*(1 if c%2 else -1) for c in codes)
                index=0
                for c in reversed(codes):index=1+c+radix*index
                mask=clause_mask(spec,row);aliases[index]=by_mask.get(mask,0)
        assert all(x is not None for x in aliases)
        namespace=f'NPFormal.FullAdder.Catalogue{n}';base=f'NPFormal.FullAdder.Catalogue{n}'
        masks=[mask for _,mask in entries];weights=[len(c) for c,_ in entries]
        args=f'.cnf worlds holds weight {len(entries)} 3 represent'
        row_args=f'.cnf worlds holds weight {len(entries)} represent'
        data=[f'def mask (i : Nat) : Nat := {lookup_tree(masks)}',
            f'def weight (i : Nat) : Nat := {lookup_tree(weights)}',
            'def holds : Holds := fun c u => !(mask c).testBit u',
            f'def worlds : List Nat := List.range {1<<n}',
            'def boundaries : List Nat := List.range 32',
            'def project (u : Nat) : Nat := u % 32',
            'def wanted (u : Nat) : Bool := decide (u < 32) &&',
            '  ((u.testBit 0).toNat+(u.testBit 1).toNat+(u.testBit 2).toNat ==',
            '    (u.testBit 3).toNat+2*(u.testBit 4).toNat)',
            'def positive : List Nat := [0,9,10,12,19,21,22,31]',
            f'def alias (i : Nat) : Nat := {lookup_tree(aliases)}',
            f'def literalCode (l : Signed (Fin {n})) : Nat := 2*l.var.val+(if l.positive then 1 else 0)',
            f'def rowCode : List (Signed (Fin {n})) \u2192 Nat',
            '  | [] => 0',f'  | l::rest => 1+literalCode l+{radix}*rowCode rest',
            f'def represent (row : List (Signed (Fin {n}))) : Option Nat :=',
            '  let id := alias (rowCode row)', '  if id = 0 then none else some (id-1)',
            f'def slice (l : Signed (Fin {n})) : Bool :=',
            f'  (BoundedCatalogue.rawRows {n} 2).all (fun row => BoundedCatalogue.rowCheck {row_args} (l::row))',
            f'theorem emptyChecked : BoundedCatalogue.rowCheck {row_args} [] = true := by decide +kernel']
        emit(base+'.Data',['NPFormal.BoundedCatalogue','NPFormal.ClauseCosts'],namespace,data)
        shards=[]
        for code in range(radix):
            shard=base+f'.Reflection{code}'
            if n<7:
                emit(shard,[base+'.Data'],namespace,[f'theorem slice{code} : slice ({literal(code)}) = true := by decide +kernel'])
            else:
                chunks=[list(range(0,radix//2)),list(range(radix//2,radix))];parts=[]
                for j,chunk in enumerate(chunks):
                    part=shard+f'Part{j}'
                    term='(['+','.join(literal(b) for b in chunk)+']).all (fun b => '+\
                        f'(BoundedCatalogue.rawRows {n} 1).all (fun row => BoundedCatalogue.rowCheck {row_args} (({literal(code)})::b::row)))'
                    emit(part,[base+'.Data'],namespace,[f'theorem slice{code}Part{j} : {term} = true := by decide +kernel'])
                    parts.append(part)
                both='((['+','.join(literal(b) for b in chunks[0])+f'] : List (Signed (Fin {n})))++['+','.join(literal(b) for b in chunks[1])+'])'
                combined=[f'theorem slice{code} : slice ({literal(code)}) = true := by',
                    '  unfold slice','  rw [BoundedCatalogue.rawRows_all_succ]',
                    '  have head : BoundedCatalogue.rowCheck '+row_args+' ['+literal(code)+'] = true := by decide +kernel',
                    '  have rest : (literals '+str(n)+').all (fun b => '+f'(BoundedCatalogue.rawRows {n} 1).all (fun row => '+
                        f'BoundedCatalogue.rowCheck {row_args} (({literal(code)})::b::row))) = true := by',
                    '    exact BoundedCatalogue.all_split (fun b => '+f'(BoundedCatalogue.rawRows {n} 1).all (fun row => '+
                        f'BoundedCatalogue.rowCheck {row_args} (({literal(code)})::b::row)))',
                    f'      (literals {n}) ['+','.join(literal(b) for b in chunks[0])+'] ['+','.join(literal(b) for b in chunks[1])+']',
                    f'      (by rfl) slice{code}Part0 slice{code}Part1',
                    '  exact Eq.mpr (Bool.and_eq_true _ _) (And.intro head rest)']
                emit(shard,parts,namespace,combined)
            shards.append(shard)
        lines=[f'theorem reflected : BoundedCatalogue.reflection {args} = true := by',
            '  rw [BoundedCatalogue.reflection,BoundedCatalogue.rawRows]',
            '  simp only [List.all_cons,List.all_flatMap,List.all_map]',
            '  change (BoundedCatalogue.rowCheck '+row_args+' [] &&',
            '    (['+','.join(literal(c) for c in range(radix))+']).all slice) = true',
            '  simp only [emptyChecked,List.all_cons,List.all_nil,Bool.true_and,Bool.and_true,'+
                ','.join(f'slice{c}' for c in range(radix))+']']
        emit(base,shards,namespace,lines)
        catalogues[n]=dict(entries=entries,module=base,namespace=namespace,pool=len(entries))
    for n,q,depth in ((6,1,1),(7,2,2)):
        spec=CNFSpec(5,n-5,3,relation(),'decision' if q==1 else 'uniform',q)
        cat=catalogues[n];records={}
        for tag,slots,room in (('m9',9,27),('l29',29,29)):
            cert=certify_exclusion(spec,slots,max_literals=room)
            path=HERE.parent/'results/optimality/circuits/full_adder'/f'{tag}-n{n}.json';path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(json.dumps(cert,separators=(',',':'))+'\n',encoding='utf-8')
            certificates.append(dict(path=path.relative_to(HERE.parent).as_posix(),sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
            records[tag]=cert
        namespace=f'NPFormal.FullAdder.Bounds{n}';base=f'NPFormal.FullAdder.Bounds{n}';C=f'FullAdder.Catalogue{n}'
        def call(tag,todo,pool,trace):
            slots,room=(9,27) if tag=='m9' else (29,29)
            return f'WitnessCover.check {C}.holds {C}.weight {C}.worlds {C}.boundaries {C}.project {C}.wanted {q} none {slots} {room} {todo} {pool} {trace}'
        def prefix(path,todo,pool,traces,left,inline=False):
            name='Prefix'+('_'.join(map(str,path)) if path else '')
            module=base+('.Leaf'+'_'.join(map(str,path)) if path else '')
            todo_text='['+','.join(map(str,todo))+']';pool_text='['+','.join(map(str,pool))+']'
            if not path:
                todo_text=C+'.positive';pool_text=f'(List.range {cat["pool"]})'
            children=[];inline_lines=[]
            branch=(left>0 or (n==7 and max(map(trace_size,traces.values()))>300)) and all(t[0]=='branch' for t in traces.values())
            if branch:
                for i,(selected,_) in enumerate(traces['m9'][1]):
                    child_pool=tuple(c for c in pool if not any(cat['entries'][c][1]>>u&1 for u in selected))
                    child_traces={tag:t[1][i][1] for tag,t in traces.items()}
                    child_module,child_name,child_lines=prefix(path+(i,),todo[1:],child_pool,child_traces,left-1,
                        inline=inline or left<=0)
                    inline_lines.extend(child_lines)
                    children.append((selected,child_module,child_name,child_pool))
            imports=[m for _,m,_,_ in children if m is not None] if branch else []
            if not imports:imports=[cat['module']]
            lines=list(inline_lines)
            for tag,t in traces.items():
                if not branch:
                    lines += [f'def {tag}{name}Trace : WitnessCover.Trace := {lean_trace(t)}',
                        f'theorem {tag}{name}Checked : {call(tag,todo_text,pool_text,tag+name+"Trace")} = true := by decide +kernel']
                    continue
                body='(.obstruction 0)'
                for selected,_,child_name,_ in reversed(children):
                    body='(if selected == ['+','.join(map(str,selected))+f'] then {tag}{child_name}Trace else '+body+')'
                lines += [f'def {tag}{name}Trace : WitnessCover.Trace := .branch (fun selected => {body})',
                    f'theorem {tag}{name}Checked : {call(tag,todo_text,pool_text,tag+name+"Trace")} = true := by',
                    f'  unfold {tag}{name}Trace','  apply WitnessCover.check_branch','  \u00b7 decide +kernel',
                    '  \u00b7 intro selected member',
                    f'    have choices : choose {q} (fiber {C}.worlds {C}.project {todo[0]}) = ['+
                        ','.join('['+','.join(map(str,s))+']' for s,_,_,_ in reversed(children))+'] := by decide +kernel',
                    '    rw [choices] at member','    simp only [List.mem_cons,List.not_mem_nil,or_false] at member',
                    '    rcases member with '+' | '.join('h'+str(i) for i in range(len(children)))]
                for selected,_,child_name,child_pool in reversed(children):
                    lines += ['    \u00b7 subst selected',
                        f'      have poolEqual : eligible {C}.holds {pool_text} ['+','.join(map(str,selected))+'] = ['+
                            ','.join(map(str,child_pool))+'] := by decide +kernel',
                        '      exact Eq.mpr (congrArg (fun ps => '+call(tag,'['+','.join(map(str,todo[1:]))+']',
                            'ps',tag+child_name+'Trace')+f' = true) poolEqual) {tag}{child_name}Checked']
            if inline:return None,name,lines
            emit(module,imports,namespace,lines)
            return module,name,[]
        prefix((),[0,9,10,12,19,21,22,31],tuple(range(cat['pool'])),
            {tag:cert['trace'] for tag,cert in records.items()},depth)
    aggregate='NPFormal.FullAdder.Examples'
    emit(aggregate,['NPFormal.FullAdder.Bounds6','NPFormal.FullAdder.Bounds7'],
        'NPFormal.FullAdder.Examples',[])
    report=dict(schema_version=1,scope='Retained five-port full adder, complete raw width-three CNF catalogues and bounded decision/at-least-two-fiber costs. Generated proofs need kernel verification; no global reduction optimum.',
        modules=modules,generated_modules=generated,certificates=certificates,certificate_path_base='np',max_leaf_trace_nodes=300,
        memory=memory,peak_job_commit_bytes=peak_memory())
    (HERE/'full_adder_examples.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(modules=len(modules),certificates=len(certificates),peak_bytes=peak_memory()),indent=2))


if __name__=='__main__':main()
