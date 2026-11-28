import NPFormal.OR4Bounds
import NPFormal.Composition
set_option linter.unusedSimpArgs false
namespace NPFormal.OR4Witnesses
open GadgetSubstitution OR4Bounds

def Source := {a : Fin 4 → Bool // source a=true}

def Model (h : Nat) (rows : Formula (Sum (Fin 4) (Fin h))) :=
  {w : (Fin 4 → Bool) × (Fin h → Bool) // evaluate .cnf rows (Sum.elim w.1 w.2)=true}

def output (a : Fin 4 → Bool) : Bool := a 0 || a 1

theorem exact_checked : (CanonicalColumns.columns 4).values.all (fun a =>
    (CanonicalColumns.columns 1).values.all (fun y =>
      decide (evaluate .cnf exactRows (Sum.elim a y)=(source a && (y 0 == output a)))))=true := by decide +kernel

theorem strict_checked : (CanonicalColumns.columns 4).values.all (fun a =>
    (CanonicalColumns.columns 2).values.all (fun y =>
      decide (evaluate .cnf strictRows (Sum.elim a y)=(source a && (y 0 == output a)))))=true := by decide +kernel

theorem exact_characterization (a : Fin 4 → Bool) (y : Fin 1 → Bool) :
    evaluate .cnf exactRows (Sum.elim a y)=(source a && (y 0 == output a)) := by
  have checked := List.all_eq_true.mp exact_checked a ((CanonicalColumns.columns 4).complete a)
  exact of_decide_eq_true (List.all_eq_true.mp checked y ((CanonicalColumns.columns 1).complete y))

theorem strict_characterization (a : Fin 4 → Bool) (y : Fin 2 → Bool) :
    evaluate .cnf strictRows (Sum.elim a y)=(source a && (y 0 == output a)) := by
  have checked := List.all_eq_true.mp strict_checked a ((CanonicalColumns.columns 4).complete a)
  exact of_decide_eq_true (List.all_eq_true.mp checked y ((CanonicalColumns.columns 2).complete y))

theorem exact_fields (w : Model 1 exactRows) : source w.val.1=true ∧ w.val.2 0=output w.val.1 := by
  have h := w.property
  simpa only [exact_characterization,Bool.and_eq_true,beq_iff_eq] using h

theorem strict_fields (w : Model 2 strictRows) : source w.val.1=true ∧ w.val.2 0=output w.val.1 := by
  have h := w.property
  simpa only [strict_characterization,Bool.and_eq_true,beq_iff_eq] using h

def exactWitnesses : WitnessEquiv Source (Model 1 exactRows) where
  encode a := ⟨(a.val,fun _ => output a.val),by rw [exact_characterization]; simp [a.property]⟩
  decode w := ⟨w.val.1,(exact_fields w).1⟩
  decode_encode a := Subtype.ext rfl
  encode_decode w := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      have eq : i=0 := by apply Fin.ext; have := i.isLt; omega
      subst i
      exact (exact_fields w).2.symm

def strictWitnesses : WitnessEquiv (Model 2 strictRows) (Source × Bool) where
  encode w := (⟨w.val.1,(strict_fields w).1⟩,w.val.2 1)
  decode pair := ⟨(pair.1.val,fun i => if i==0 then output pair.1.val else pair.2),by
    rw [strict_characterization]
    simp [pair.1.property]⟩
  decode_encode w := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      by_cases zero : i=0
      · subst i
        simpa using (strict_fields w).2.symm
      · have one : i=1 := by
          apply Fin.ext
          have notZero : i.val≠0 := by intro h; exact zero (Fin.ext h)
          have := i.isLt
          omega
        subst i
        rfl
  encode_decode pair := by
    apply Prod.ext
    · exact Subtype.ext rfl
    · rfl

end NPFormal.OR4Witnesses
