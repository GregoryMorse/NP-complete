"""Export bounded search traces; Lean checks every branch without trusting search."""
import hashlib
import json
import sys
import time
from itertools import product
from pathlib import Path

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent.parent))
from np.optimality.columns import canonical_matrix
from np.optimality.relations import make_spec
from np.optimality.spec import boundary_masks,semantic_catalog,clause_mask
from np.optimality.memory import limit_memory,peak_memory


def refute(kills,pool,slots,rows,*,max_nodes=200_000,seconds=30):
    started=time.monotonic();nodes=0
    def visit(ps,b,live):
        nonlocal nodes
        nodes+=1
        if nodes>max_nodes or time.monotonic()-started>seconds:raise TimeoutError('trace budget exhausted')
        if not live:raise ValueError('a feasible cover exists inside the requested bound')
        if not b:return ('exhausted',)
        union=0;maximum=0
        for c in ps:
            mask=kills[c]&live;union|=mask;maximum=max(maximum,mask.bit_count())
        if union!=live:return ('missing',((live&~union)&-(live&~union)).bit_length()-1)
        if b*maximum<live.bit_count():return ('capacity',maximum)
        pending=live;options=None;pivot=None
        while pending:
            bit=pending&-pending;pending^=bit
            choices=[c for c in ps if kills[c]&bit]
            if options is None or len(choices)<len(options):options=choices;pivot=bit.bit_length()-1
        options.sort(key=lambda c:-(kills[c]&live).bit_count())
        remaining=list(ps);branches=[]
        for c in options:
            remaining.remove(c)
            branches.append((c,visit(remaining,b-1,live&~kills[c])))
        answer=('missing',pivot)
        for c,inside in reversed(branches):answer=('split',c,inside,answer)
        return answer
    tree=visit(list(pool),slots,rows)
    return tree,dict(search_nodes=nodes,seconds=time.monotonic()-started)


def lean_tree(tree):
    tag=tree[0]
    if tag=='split':return f'(.split {tree[1]} {lean_tree(tree[2])} {lean_tree(tree[3])})'
    if tag=='exhausted':return '.exhausted'
    return f'(.{tag} {tree[1]})'


def lookup_tree(values,offset=0):
    if len(set(values))==1:return str(values[0])
    mid=len(values)//2
    return f'(if i < {offset+mid} then {lookup_tree(values[:mid],offset)} else {lookup_tree(values[mid:],offset+mid)})'


def reflection_proofs(prefix,family,n,pool):
    kind='exactOne' if family=='exact-one' else 'nae'
    args=f'.{kind} {prefix}Selected {prefix}Bad {prefix}Kills {pool} {prefix}Represent'
    literals=[f'⟨⟨{i//2},by decide⟩,{str(bool(i%2)).lower()}⟩' for i in range(2*n)]
    result=[]
    for i,lit in enumerate(literals):
        result.append(f'theorem {prefix}Slice{i} : reflectionSlice {args} ({lit}) = true := by decide +kernel')
    result.extend([f'theorem {prefix}Reflection : reflection {args} = true := by',
        f'  change ([{",".join(literals)}]).all (reflectionSlice {args}) = true',
        '  simp only [List.all_cons,List.all_nil,Bool.true_and,'+','.join(f'{prefix}Slice{i}' for i in range(2*n))+']'])
    return result


def main():
    memory=limit_memory(2000)
    examples=[]
    lines=['import NPFormal.TemplateBridge','set_option maxRecDepth 100000',
           'set_option maxHeartbeats 100000000','set_option Elab.async false','namespace NPFormal.CoverExamples',
           'open CoverChecker GadgetSubstitution TemplateBridge',
           '/- Kernel-checked cover traces and exhaustive signed-triple reflection.',
           'The generic bridge states the remaining canonical matrix binding. -/']
    header=list(lines); generated_files=[]
    for source,family,mode,minimum,name in [
        ('or-gate','exact-one','none',3,'orExactOne'),
        ('xor-gate','exact-one','none',3,'xorExactOne'),
        ('or-gate','nae','anchored',3,'orNAE'),
        ('xor-gate','nae','anchored',8,'xorNAE')]:
        lines=list(header)
        original=make_spec(source,family=family,reference_mode=mode,auxiliary=int(mode=='anchored'),contract='decision')
        spec,selected,matrix=canonical_matrix(original)
        entries=[(tuple(row),mask) for row,mask in semantic_catalog(spec) if not mask&selected]
        masks=boundary_masks(spec)
        bad=sum(mask for truth,mask in zip(spec.relation,masks) if not truth)
        kills=[mask for _,mask in entries];pool=list(range(len(kills)))
        dual_rows={'xorExactOne': [2, 4, 7], 'orNAE': [1, 18, 18, 36, 36, 81, 145, 193, 212, 212, 226, 226], 'xorNAE': [4, 18, 39, 50, 68, 71, 130, 135, 145, 148, 161, 162, 193, 212, 231, 241]}
        if name in dual_rows:
            certificate_rows=dual_rows[name]
            maximum=max(sum(bool(mask&(1<<u)) for u in certificate_rows) for mask in kills)
            tree=('capacity',maximum)
            statistics=dict(search_nodes=0,seconds=0,certificate='exact integral scaling of a dual LP witness')
            assert (minimum-1)*maximum<len(certificate_rows)
            assert all(bad&(1<<u) for u in certificate_rows)
        else:
            certificate_rows=[i for i in range(1<<spec.nvars) if bad&(1<<i)]
            tree,statistics=refute(kills,pool,minimum-1,bad)
        by_mask={mask:i for i,mask in enumerate(kills)}
        aliases=[];literal_count=2*spec.nvars
        for raw in product(range(literal_count),repeat=3):
            row=tuple((i//2+1)*(1 if i%2 else -1) for i in raw)
            mask=clause_mask(spec,row)
            if mask&selected:aliases.append(0)
            elif mask in by_mask:aliases.append(by_mask[mask])
            elif not mask:aliases.append(0)
            else:raise AssertionError('semantic catalogue lost a signed triple')
        rows=certificate_rows
        prefix=f'{name}'
        b=4 if mode=='anchored' else 3
        selected_codes=[u+sum(((col>>r)&1)<<(b+i) for i,col in enumerate(matrix['missing_column_pairs'])) for r,u in enumerate(matrix['positive_boundary_rows'])]
        lines += [f'def {prefix}Masks : Array Nat := #[{",".join(map(str,kills))}]',
                  f'def {prefix}Kills : Kills := fun c u => ({prefix}Masks[c]?.getD 0).testBit u',
                  f'def {prefix}Pool : List Nat := List.range {len(pool)}',
                  f'def {prefix}Bad : List Nat := [{",".join(map(str,rows))}]',
                  f'def {prefix}Trace : Trace := {lean_tree(tree)}',
                  f'theorem {prefix}Checked : check {prefix}Kills (fun _ => 0) {prefix}Pool {minimum-1} 0 {prefix}Bad {prefix}Trace = true := by decide +kernel',
                  f'theorem {prefix}Lower (chosen : List Nat)',
                  f'    (members : ∀ c ∈ chosen, c ∈ {prefix}Pool)',
                  f'    (covers : ∀ u ∈ {prefix}Bad, ∃ c ∈ chosen, {prefix}Kills c u = true) : {minimum} ≤ chosen.length :=',
                  f'  cardinal_lower_bound {prefix}Kills {prefix}Pool {prefix}Bad {minimum} {prefix}Trace {prefix}Checked chosen members covers',
                  f'def {prefix}Selected : List Nat := [{",".join(str(i) for i in selected_codes)}]',
                  f'def {prefix}AliasLookup (i : Nat) : Nat := {lookup_tree(aliases)}',
                  f'def {prefix}Code (l : Signed (Fin {spec.nvars})) : Nat := 2*l.var.val+(if l.positive then 1 else 0)',
                  f'def {prefix}Represent (a b c : Signed (Fin {spec.nvars})) : Nat :=',
                  f'  {prefix}AliasLookup (({prefix}Code a*{literal_count}+{prefix}Code b)*{literal_count}+{prefix}Code c)',
                  *reflection_proofs(prefix,family,spec.nvars,len(pool)),
                  f'theorem {prefix}FormulaLower (rows : Formula (Fin {spec.nvars}))',
                  f'    (arity : ∀ row ∈ rows, row.length = 3)',
                  f'    (valid : ∀ u ∈ {prefix}Selected, evaluate .{"exactOne" if family=="exact-one" else "nae"} rows (world {spec.nvars} u) = true)',
                  f'    (invalid : ∀ u ∈ {prefix}Bad, evaluate .{"exactOne" if family=="exact-one" else "nae"} rows (world {spec.nvars} u) = false) : {minimum} ≤ rows.length :=',
                  f'  lower_bound .{"exactOne" if family=="exact-one" else "nae"} {prefix}Selected {prefix}Bad {prefix}Kills {len(pool)} {minimum} {prefix}Represent {prefix}Reflection {prefix}Trace {prefix}Checked rows arity valid invalid']
        module='Cover/'+name[0].upper()+name[1:]
        lines.append('end NPFormal.CoverExamples')
        generated='\n'.join(lines)+'\n'
        out=ROOT/'NPFormal'/(module+'.lean');out.parent.mkdir(exist_ok=True)
        if family=='nae':
            cut=generated.index(f'theorem {name}Slice0 :')
            stop=generated.index(f'theorem {name}Reflection :')
            data=ROOT/'NPFormal'/(module+'Data.lean')
            data.write_text(generated[:cut]+'end NPFormal.CoverExamples\n',encoding='utf-8')
            generated_files.append((module+'Data',data))
            shards=[]
            for j in range(4):
                begin=generated.index(f'theorem {name}Slice{j*4} :')
                end=generated.index(f'theorem {name}Slice{j*4+4} :') if j<3 else stop
                shard=module+'Reflection'+str(j)
                path=ROOT/'NPFormal'/(shard+'.lean')
                path.write_text('import NPFormal.'+(module+'Data').replace('/','.')+'\n'+
                    '\n'.join(header[1:])+'\n'+generated[begin:end]+'end NPFormal.CoverExamples\n',encoding='utf-8')
                generated_files.append((shard,path));shards.append(shard)
            imports=''.join('import NPFormal.'+m.replace('/','.')+'\n' for m in shards)
            out.write_text(imports+'\n'.join(header[1:])+'\n'+generated[stop:],encoding='utf-8')
        else:
            out.write_text(generated,encoding='utf-8')
        generated_files.append((module,out))
        examples.append(dict(name=name,specification=spec.json(),selected=selected,
            matrix=matrix,minimum_constraints=minimum,eligible_constraints=[list(row) for row,_ in entries],
            killed_masks=kills,bad_rows=rows,trace=tree,aliases=aliases,statistics=statistics,
            lean_scope='All-helper signed-triple constraint lower bound after reflected catalogue and canonical matrix binding in GlobalExamples; not unrestricted reduction optimality.'))
    generated=''.join('import NPFormal.'+module.replace('/','.')+'\n' for module,_ in generated_files if module in ['Cover/OrExactOne','Cover/XorExactOne','Cover/OrNAE','Cover/XorNAE'])
    (ROOT/'NPFormal/CoverExamples.lean').write_text(generated,encoding='utf-8')
    report=dict(schema_version=1,memory=memory,peak_job_commit_bytes=peak_memory(),examples=examples,
                generated_sha256=hashlib.sha256((ROOT/'NPFormal/CoverExamples.lean').read_bytes()).hexdigest(),
                generated_modules={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for _,p in generated_files})
    (ROOT/'cover_examples.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps([dict(name=e['name'],rows=len(e['bad_rows']),constraints=len(e['killed_masks']),**e['statistics']) for e in examples],indent=2))


if __name__=='__main__':main()
