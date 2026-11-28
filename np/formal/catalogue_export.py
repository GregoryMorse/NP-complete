"""Reusable exporter for complete bounded raw-CNF catalogue proofs."""
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.parent))
sys.path.insert(0, str(ROOT/'formal'))
from np.optimality.spec import semantic_catalog, clause_mask
from export_cover_examples import lookup_tree

OPTIONS = ['set_option autoImplicit false','set_option warningAsError true',
    'set_option linter.unusedSimpArgs false','set_option maxRecDepth 100000',
    'set_option maxHeartbeats 100000000','set_option Elab.async false']


def literal(code):
    return '⟨⟨'+str(code//2)+',by decide⟩,'+str(bool(code%2)).lower()+'⟩'


def module_text(imports, namespace, lines):
    return '\n'.join(['import '+m for m in imports]+OPTIONS+[
        'namespace '+namespace,'open GadgetSubstitution TemplateBridge RepresentationChecker']+
        lines+['end '+namespace])+'\n'


def export_catalogue(spec, base, wanted_expression):
    """Return modules in dependency order. No generated result is trusted.

    The caller states wanted in Lean; certificate checking uses that definition.
    Reflection independently checks every raw signed/repeated row and world.
    Larger catalogues may require further internal proof sharding.
    """
    n, width = spec.nvars, spec.width
    if width != 3 or n > 6:
        raise ValueError('this staged sharding policy supports width three through six slots')
    entries = semantic_catalog(spec)
    by_mask = {mask:i+1 for i,(_,mask) in enumerate(entries)}
    radix = 2*n
    aliases = [None]*sum(radix**k for k in range(width+1))
    for size in range(width+1):
        for codes in product(range(radix),repeat=size):
            row = tuple((c//2+1)*(1 if c%2 else -1) for c in codes)
            index = 0
            for c in reversed(codes):
                index = 1+c+radix*index
            aliases[index] = by_mask.get(clause_mask(spec,row),0)
    assert all(x is not None for x in aliases)
    bound = 1 << spec.boundary
    pool = len(entries)
    args = f'.cnf worlds holds weight {pool} 3 represent'
    row_args = f'.cnf worlds holds weight {pool} represent'
    data = [f'def mask (i : Nat) : Nat := {lookup_tree([m for _,m in entries])}',
        f'def weight (i : Nat) : Nat := {lookup_tree([len(c) for c,_ in entries])}',
        'def holds : Holds := fun c u => !(mask c).testBit u',
        f'def worlds : List Nat := List.range {1 << n}',
        f'def boundaries : List Nat := List.range {bound}',
        f'def project (u : Nat) : Nat := u % {bound}',
        f'def wanted (u : Nat) : Bool := decide (u < {bound}) && ({wanted_expression})',
        'def positive : List Nat := ['+','.join(str(i) for i,b in enumerate(spec.relation) if b)+']',
        f'def alias (i : Nat) : Nat := {lookup_tree(aliases)}',
        f'def literalCode (l : Signed (Fin {n})) : Nat := 2*l.var.val+(if l.positive then 1 else 0)',
        f'def rowCode : List (Signed (Fin {n})) → Nat',
        '  | [] => 0',f'  | l::rest => 1+literalCode l+{radix}*rowCode rest',
        f'def represent (row : List (Signed (Fin {n}))) : Option Nat :=',
        '  let id := alias (rowCode row)','  if id = 0 then none else some (id-1)',
        f'def slice (l : Signed (Fin {n})) : Bool :=',
        f'  (BoundedCatalogue.rawRows {n} 2).all (fun row => BoundedCatalogue.rowCheck {row_args} (l::row))',
        f'theorem emptyChecked : BoundedCatalogue.rowCheck {row_args} [] = true := by decide +kernel']
    modules = {base+'.Data':module_text(['NPFormal.BoundedCatalogue'],base,data)}
    shards = []
    for code in range(radix):
        name = base+f'.Slice{code}'
        if n < 5:
            modules[name] = module_text([base+'.Data'],base,
                [f'theorem slice{code} : slice ({literal(code)}) = true := by decide +kernel'])
        else:
            # Bound each computation proof's row/world product. Imported opaque
            # lemmas allow the final slice to assemble without expanding tables.
            chunk_size = max(1,2000//((1 << n)*(radix+1)))
            chunks = [list(range(i,min(radix,i+chunk_size))) for i in range(0,radix,chunk_size)]
            parts = []
            predicate = 'fun b => '+f'(BoundedCatalogue.rawRows {n} 1).all (fun row => '+\
                f'BoundedCatalogue.rowCheck {row_args} (({literal(code)})::b::row))'
            for j,chunk in enumerate(chunks):
                part = name+f'Part{j}'
                term = '(['+','.join(literal(c) for c in chunk)+']).all ('+predicate+')'
                modules[part] = module_text([base+'.Data'],base,
                    [f'theorem slice{code}Part{j} : {term} = true := by decide +kernel'])
                parts.append(part)
            # Prove suffix concatenations using an explicit list equality, so
            # elaboration never normalizes the large semantic predicate.
            text = lambda codes:'['+','.join(literal(c) for c in codes)+']'
            lines = []
            for j in reversed(range(len(chunks))):
                tail = [c for chunk in chunks[j:] for c in chunk]
                suffix = f'slice{code}Suffix{j}'
                lines += [f'theorem {suffix} : ({text(tail)}).all ({predicate}) = true := by']
                if j == len(chunks)-1:
                    lines.append(f'  exact slice{code}Part{j}')
                else:
                    rest = [c for chunk in chunks[j+1:] for c in chunk]
                    lines.append('  exact BoundedCatalogue.all_split ('+predicate+') '+text(tail)+' '+
                        text(chunks[j])+' '+text(rest)+f' (by rfl) slice{code}Part{j} slice{code}Suffix{j+1}')
            lines += [f'theorem slice{code} : slice ({literal(code)}) = true := by',
                '  unfold slice','  rw [BoundedCatalogue.rawRows_all_succ]',
                '  have head : BoundedCatalogue.rowCheck '+row_args+' ['+literal(code)+'] = true := by decide +kernel',
                f'  have rest : (literals {n}).all ({predicate}) = true := by',
                f'    exact slice{code}Suffix0',
                '  exact Eq.mpr (Bool.and_eq_true _ _) (And.intro head rest)']
            modules[name] = module_text(parts,base,lines)
        shards.append(name)
    lines = [f'theorem reflected : BoundedCatalogue.reflection {args} = true := by',
        '  rw [BoundedCatalogue.reflection,BoundedCatalogue.rawRows]',
        '  simp only [List.all_cons,List.all_flatMap,List.all_map]',
        '  change (BoundedCatalogue.rowCheck '+row_args+' [] &&',
        '    (['+','.join(literal(c) for c in range(radix))+']).all slice) = true',
        '  simp only [emptyChecked,List.all_cons,List.all_nil,Bool.true_and,Bool.and_true,'+
        ','.join(f'slice{c}' for c in range(radix))+']']
    modules[base] = module_text(shards,base,lines)
    return modules,dict(pool=pool,raw_codes=len(aliases),worlds=1 << n)
