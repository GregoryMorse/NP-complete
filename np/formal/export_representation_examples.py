"""Export reusable catalogues and memory-bounded representation refutations."""
import hashlib
import json
import sys
from pathlib import Path
from itertools import product
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent.parent))
from np.optimality.memory import limit_memory,peak_memory
from np.optimality.relations import make_spec
from np.optimality.spec import semantic_catalog,clause_mask,assignments
from np.optimality.representation import representation_search
from export_cover_examples import lookup_tree
OPTIONS=['set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 100000000']
OPEN='open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge'


def main():
    memory=limit_memory(2000);records=[];catalogues={};generated={}
    def emit(module,imports,namespace,lines):
        path=ROOT/(module.replace('.','/')+'.lean');path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text('\n'.join(['import '+s for s in imports]+OPTIONS+['namespace '+namespace,OPEN]+lines+['end '+namespace])+'\n',encoding='utf-8')
        generated[path.relative_to(ROOT).as_posix()]=hashlib.sha256(path.read_bytes()).hexdigest()
        return path
    def catalogue(spec):
        key=(spec.family,spec.nvars,spec.reference_mode)
        if key in catalogues:return catalogues[key]
        n=spec.nvars;kind='exactOne' if spec.family=='exact-one' else 'nae'
        name=('ExactOne' if kind=='exactOne' else 'AnchoredNAE')+str(n)
        p='NPFormal.TripleCatalogues.'+name;namespace='NPFormal.TripleCatalogues'
        entries=semantic_catalog(spec);masks=[v for _,v in entries];worlds=list(assignments(spec))
        by_mask={mask:i+1 for i,(_,mask) in enumerate(entries)};radix=2*n;aliases=[]
        for raw in product(range(radix),repeat=3):
            row=tuple((i//2+1)*(1 if i%2 else -1) for i in raw)
            mask=clause_mask(spec,row);aliases.append(0 if not mask else by_mask[mask])
        data=[f'def {name}Mask (i : Nat) : Nat := {lookup_tree(masks)}',
            f'def {name}Holds : Holds := fun c u => !({name}Mask c).testBit u',
            f'def {name}Alias (i : Nat) : Nat := {lookup_tree(aliases)}',
            f'def {name}Code (l : Signed (Fin {n})) : Nat := 2*l.var.val+(if l.positive then 1 else 0)',
            f'def {name}Represent (a b c : Signed (Fin {n})) : Option Nat :=',
            f'  let code := {name}Alias (({name}Code a*{radix}+{name}Code b)*{radix}+{name}Code c)',
            f'  if code = 0 then none else some (code-1)',
            f'def {name}Worlds : List Nat := [{",".join(map(str,worlds))}]']
        emit(p+'.Data',['NPFormal.CatalogueBridge'],namespace,data)
        literals=[f'\u27e8\u27e8{i//2},by decide\u27e9,{str(bool(i%2)).lower()}\u27e9' for i in range(radix)]
        args=f'.{kind} {name}Worlds {name}Holds {len(entries)} {name}Represent'
        shards=[]
        for k in range((radix+3)//4):
            lines=[f'theorem {name}Slice{i} : semanticSlice {args} ({literals[i]}) = true := by decide +kernel'
                for i in range(k*4,min(k*4+4,radix))]
            emit(p+f'.Reflection{k}',[p+'.Data'],namespace,lines);shards.append(p+f'.Reflection{k}')
        lines=[f'theorem {name}Reflected : semanticReflection {args} = true := by',
            f'  change ([{",".join(literals)}]).all (semanticSlice {args}) = true',
            '  simp only [List.all_cons,List.all_nil,Bool.true_and,'+','.join(name+f'Slice{i}' for i in range(radix))+']']
        emit(p,shards,namespace,lines)
        value=dict(name=name,module=p,n=n,kind=kind,pool=len(entries),worlds=worlds,masks=masks,
            aliases=aliases,clauses=[list(row) for row,_ in entries],semantic_reflection=namespace+'.'+name+'Reflected')
        catalogues[key]=value;return value
    cases=[(source,'exact-one','none',h,f'{prefix}ExactOneH{h}')
        for source,prefix in [('or-gate','or'),('xor-gate','xor')] for h in range(3)]
    cases += [('xor-gate','nae','anchored',h,f'xorNAEH{h}') for h in (1,2)]
    for source,family,mode,h,name in cases:
        spec=make_spec(source,family=family,reference_mode=mode,auxiliary=h,contract='decision')
        search=representation_search(spec)
        if search['status']!='infeasible_entire_template':raise ValueError('exclusion not established')
        cat=catalogue(spec);core=cat['name'];n=cat['n'];kind=cat['kind'];pool=list(range(cat['pool']))
        worlds=cat['worlds'];positive=[x for x,v in enumerate(spec.relation) if v]
        p='NPFormal.Representation.'+name[0].upper()+name[1:];namespace='NPFormal.RepresentationExamples'
        data=[f'open TripleCatalogues',f'abbrev {name}Holds := {core}Holds',
            f'abbrev {name}Worlds := {core}Worlds',f'def {name}Project (u : Nat) : Nat := u % 8',
            f'def {name}Wanted (x : Nat) : Bool := #[{",".join(str(v).lower() for v in spec.relation)}][x]?.getD false',
            f'def {name}Positive : List Nat := [{",".join(map(str,positive))}]']
        call=f'check {name}Holds {name}Worlds (List.range 8) {name}Project {name}Wanted 1 none'
        imports=[cat['module']];lines=data[:]
        if family=='exact-one' and h==2:
            emit(p+'.Data',imports,namespace,data);imports=[];lines=[]
            groups=[list(reversed([u for u in worlds if u%8==x])) for x in positive[:2]]
            def restricted(selected):return [c for c in pool if all(not cat['masks'][c]&(1<<u) for u in selected)]
            for i,u in enumerate(groups[0]):
                for j,v in enumerate(groups[1]):
                    suffix=f'{i}_{j}';leafPool=restricted([u,v])
                    emit(p+'.Leaf'+suffix,[p+'.Data'],namespace,[
                        f'def {name}Pool{suffix} : List Nat := [{",".join(map(str,leafPool))}]',
                        f'theorem {name}Leaf{suffix} : {call} [{",".join(map(str,positive[2:]))}] {name}Pool{suffix} = true := by decide +kernel'])
                    imports.append(p+'.Leaf'+suffix)
            def branch_theorem(theorem_name,todo,current_pool,choices,child_names):
                target=f'{call} [{",".join(map(str,todo))}] ({current_pool}) = true'
                result=[f'theorem {theorem_name} : {target} := by','  apply check_branch',
                    '  \u00b7 decide +kernel','  \u00b7 intro selected hm',
                    f'    have values : choose 1 (fiber {name}Worlds {name}Project {todo[0]}) = [{",".join("["+str(u)+"]" for u in choices)}] := by decide +kernel',
                    '    rw [values] at hm','    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm',
                    '    rcases hm with '+' | '.join('h'+str(k) for k in range(len(choices)))]
                for k,(child,child_pool) in enumerate(child_names):
                    result += [f'    \u00b7 subst selected',f'      change {call} [{",".join(map(str,todo[1:]))}] ({child_pool}) = true',f'      exact {child}']
                return result
            for i,u in enumerate(groups[0]):
                parentPool='['+','.join(map(str,restricted([u])))+']'
                lines+=branch_theorem(name+f'Prefix{i}',positive[1:],parentPool,groups[1],
                    [(name+f'Leaf{i}_{j}',name+f'Pool{i}_{j}') for j in range(len(groups[1]))])
            lines+=branch_theorem(name+'Checked',positive,f'List.range {cat["pool"]}',groups[0],
                [(name+f'Prefix{i}','['+','.join(map(str,restricted([u])))+']') for i,u in enumerate(groups[0])])
        else:
            lines += [f'theorem {name}Checked : {call} {name}Positive (List.range {cat["pool"]}) = true := by decide +kernel']
        lines += ['open TripleCatalogues',f'theorem {name}Infeasible (rows : Formula (Fin {n})) (arity : \u2200 row \u2208 rows, row.length = 3) :',
            f'    \u00ac FormulaValid .{kind} {name}Worlds {name}Project {name}Wanted 1 none rows :=',
            f'  infeasible .{kind} {name}Worlds (List.range 8) {name}Project {name}Wanted 1 none {cat["pool"]}',
            f'    {core}Represent {name}Holds {core}Reflected {name}Positive {name}Checked rows arity']
        emit(p,imports,namespace,lines)
        records.append(dict(name=name,specification=spec.json(),catalogue=core,
            untrusted_search=search,module=p,theorem=namespace+'.'+name+'Infeasible',
            scope='All signed triple formulas at the named declared slots and decoder, with no constraint-count cap.'))
    aggregate=ROOT/'NPFormal/RepresentationExamples.lean'
    aggregate.write_text(''.join('import '+r['module']+'\n' for r in records),encoding='utf-8')
    (ROOT/'representation_examples.json').write_text(json.dumps(dict(schema_version=1,
        examples=records,catalogues=list(catalogues.values()),generated_modules=generated,memory=memory,
        peak_job_commit_bytes=peak_memory(),aggregate_sha256=hashlib.sha256(aggregate.read_bytes()).hexdigest()),indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(exclusions=len(records),shared_catalogues=len(catalogues),modules=len(generated)),indent=2))

if __name__=='__main__':main()
