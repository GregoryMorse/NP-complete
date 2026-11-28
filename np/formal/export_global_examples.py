"""Generate the closed matrix bindings for the kernel-checked cover examples."""
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parent


def main():
    report=json.loads((ROOT/'cover_examples.json').read_text(encoding='utf-8'))
    lines=['import NPFormal.CoverExamples','set_option Elab.async false',
        'set_option maxRecDepth 100000','set_option maxHeartbeats 10000000',
        'namespace NPFormal.GlobalExamples',
        'open GadgetSubstitution TemplateBridge CanonicalColumns CoverExamples']
    for e in report['examples']:
        p=e['name'];anchored=e['specification']['reference_mode']=='anchored'
        b=4 if anchored else 3;N=8;kind='nae' if anchored else 'exactOne'
        positive=e['matrix']['positive_boundary_rows']
        codes=[u+sum(((col>>r)&1)<<(b+i) for i,col in enumerate(e['matrix']['missing_column_pairs'])) for r,u in enumerate(positive)]
        op='Bool.xor (x 0) (x 1)' if p.startswith('xor') else '(x 0 || x 1)'
        lines += [f'def {p}Boundary (r : Fin 4) (i : Fin {b}) : Bool :=',
            f'  (#[{",".join(map(str,positive))}][r.val]?.getD 0).testBit i.val',
            f'def {p}Relation (x : Fin {b} \u2192 Bool) : Bool := x 2 == {op}',
            f'def {p}Domain (_x : Fin {b} \u2192 Bool) : Bool := '+('!(_x 3)' if anchored else 'true'),
            f'def {p}SelectedCode (r : Fin 4) : Nat := #[{",".join(map(str,codes))}][r.val]?.getD 0',
            f'def {p}EncodeVar : TargetVars {p}Boundary \u2192 Fin 8',
            f'  | .inl i => \u27e8i.val,by have h := i.isLt; omega\u27e9',
            f'  | .inr i => \u27e8{b}+i.val,by',
            f'      have h := i.isLt; have size : (missing {p}Boundary).length = {8-b} := by decide +kernel',
            f'      omega\u27e9',
            f'theorem {p}Positive : \u2200 r, {p}Domain ({p}Boundary r) = true \u2227 {p}Relation ({p}Boundary r) = true := by decide +kernel',
            f'theorem {p}CompleteChecked : ((columns {b}).values.all (fun x =>',
            f'    if {p}Domain x && {p}Relation x then (List.finRange 4).any (fun r => decide ({p}Boundary r = x)) else true)) = true := by decide +kernel',
            f'theorem {p}CompleteRows (x : Fin {b} \u2192 Bool) (hd : {p}Domain x = true) (hr : {p}Relation x = true) :',
            f'    \u2203 r, {p}Boundary r = x := by',
            f'  have h := List.all_eq_true.mp {p}CompleteChecked x ((columns {b}).complete x)',
            f'  simp only [hd,hr,Bool.true_and,\u2193reduceIte] at h',
            f'  obtain \u27e8r,_,he\u27e9 := List.any_eq_true.mp h',
            f'  exact \u27e8r,of_decide_eq_true he\u27e9',
            f'theorem {p}Matrix : \u2200 r v, world 8 ({p}SelectedCode r) ({p}EncodeVar v) = canonical {p}Boundary r v := by',
            f'  have ports : \u2200 (r : Fin 4) (i : Fin {b}),',
            f'      world 8 ({p}SelectedCode r) ({p}EncodeVar (.inl i)) = canonical {p}Boundary r (.inl i) := by decide +kernel',
            f'  have helpers : \u2200 (r : Fin 4) (i : Fin (missing {p}Boundary).length),',
            f'      world 8 ({p}SelectedCode r) ({p}EncodeVar (.inr i)) = canonical {p}Boundary r (.inr i) := by decide +kernel',
            f'  intro r v; cases v with',
            f'  | inl i => exact ports r i',
            f'  | inr i => exact helpers r i',
            f'theorem {p}BadChecked : {p}Bad.all (fun u =>',
            f'    {p}Domain (fun i => world 8 u ({p}EncodeVar (.inl i))) &&',
            f'    !({p}Relation (fun i => world 8 u ({p}EncodeVar (.inl i))))) = true := by decide +kernel',
            f'theorem {p}BadSound (u : Nat) (hu : u \u2208 {p}Bad) :',
            f'    {p}Domain (fun i => world 8 u ({p}EncodeVar (.inl i))) = true \u2227',
            f'    \u00ac {p}Relation (fun i => world 8 u ({p}EncodeVar (.inl i))) = true := by',
            f'  have raw := List.all_eq_true.mp {p}BadChecked u hu',
            f'  have h : {p}Domain (fun i => world 8 u ({p}EncodeVar (.inl i))) = true \u2227 {p}Relation (fun i => world 8 u ({p}EncodeVar (.inl i))) = false := by simpa using raw',
            f'  refine \u27e8h.1,?_\u27e9',
            f'  intro contra; simp [contra] at h',
            f'/-- Global helper-count bound for this explicitly stated signed-triple template. -/',
            f'theorem {p}AllHelpers : \u2200 (H : Type) (rows : Formula (Sum (Fin {b}) H)),',
            f'    (\u2200 row \u2208 rows, row.length = 3) \u2192',
            f'    RealizesOn .{kind} rows (fun x => {p}Relation x = true) (fun x => {p}Domain x = true) \u2192',
            f'    {e["minimum_constraints"]} \u2264 rows.length :=',
            f'  TemplateBridge.all_helper_lower_bound .{kind} {p}Boundary (fun x => {p}Relation x = true)',
            f'    (fun x => {p}Domain x = true) {p}Positive {p}CompleteRows {p}EncodeVar {p}SelectedCode',
            f'    {p}Bad {p}Matrix {p}BadSound {p}Kills {len(e["killed_masks"])} {e["minimum_constraints"]} {p}Represent',
            f'    (by change reflection .{kind} {p}Selected {p}Bad {p}Kills {len(e["killed_masks"])} {p}Represent = true; exact {p}Reflection)',
            f'    {p}Trace {p}Checked']
    lines.append('end NPFormal.GlobalExamples')
    (ROOT/'NPFormal/GlobalExamples.lean').write_text('\n'.join(lines)+'\n',encoding='utf-8')

if __name__=='__main__':main()
