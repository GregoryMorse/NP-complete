import AxisRows
import NPFormal.GridSelection
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.AxisModels
open GadgetSubstitution AxisRows

def count {n : Nat} (a : Fin n → Bool) : Nat := (List.ofFn fun i => AxisSemantics.bit (a i)).sum

theorem count_succ {n : Nat} (a : Fin (n+1) → Bool) :
    count a=AxisSemantics.bit (a 0)+count (fun i => a i.succ) := by
  simp only [count,List.ofFn_succ,List.sum_cons]

theorem zero_iff {n : Nat} (a : Fin n → Bool) : count a=0 ↔ ∀ i,a i=false := by
  induction n with
  | zero => simp [count,Fin.elim0]
  | succ n ih =>
    rw [count_succ,Nat.add_eq_zero_iff,ih]
    constructor
    · rintro ⟨head,tail⟩ i
      refine Fin.cases ?_ tail i
      cases h : a 0 <;> simp [AxisSemantics.bit,h] at head ⊢
    · intro none
      exact ⟨by simp [AxisSemantics.bit,none 0],fun i => none i.succ⟩

def oneHot {n : Nat} (a : Fin n → Bool) (j : Fin n) : Prop := ∀ i,a i=true ↔ i=j

theorem one_iff {n : Nat} (a : Fin n → Bool) : count a=1 ↔ ∃ j,oneHot a j := by
  induction n with
  | zero => simp [count,Fin.elim0]
  | succ n ih =>
    rw [count_succ]
    constructor
    · intro rightCount
      cases h : a 0 with
      | false =>
        have one : count (fun i : Fin n => a i.succ)=1 := by simpa [AxisSemantics.bit,h] using rightCount
        obtain ⟨j,w⟩ := (ih _).mp one
        refine ⟨j.succ,fun i => Fin.cases (by simp [h,Ne.symm (Fin.succ_ne_zero j)]) (fun t => ?_) i⟩
        simpa using w t
      | true =>
        have zero : count (fun i : Fin n => a i.succ)=0 := by
          simp only [AxisSemantics.bit,h,ite_true] at rightCount
          omega
        have none := (zero_iff _).mp zero
        exact ⟨0,fun i => Fin.cases (by simp [h]) (fun t => by simp [none t,Fin.succ_ne_zero t]) i⟩
    · rintro ⟨j,chosen⟩
      refine Fin.cases (fun root => ?_) (fun t tail => ?_) j chosen
      · have head := (root 0).mpr rfl
        have other (i : Fin n) : a i.succ=false := Bool.eq_false_iff.mpr (fun h => Fin.succ_ne_zero i ((root i.succ).mp h))
        rw [(zero_iff _).mpr other]
        simp [AxisSemantics.bit,head]
      · have head : a 0=false := Bool.eq_false_iff.mpr (fun h => Fin.succ_ne_zero t ((tail 0).mp h).symm)
        have one := (ih (fun i : Fin n => a i.succ)).mpr ⟨t,fun i => by simpa using tail i.succ⟩
        rw [one]
        simp [AxisSemantics.bit,head]

theorem trace_iff {n : Nat} (p : Fin (n+1) → Bool) (v : Fin n → Bool) :
    AxisSemantics.prefixes (p 0) (List.ofFn fun i => (v i,p i.succ)) ↔
      ∀ i : Fin n,p i.succ=(p i.castSucc || v i) := by
  induction n with
  | zero => simp [AxisSemantics.prefixes,Fin.elim0]
  | succ n ih =>
    rw [List.ofFn_succ]
    change p (Fin.succ 0)=(p 0 || v 0) ∧
      AxisSemantics.prefixes (p (Fin.succ 0)) (List.ofFn fun i : Fin n => (v i.succ,p i.succ.succ)) ↔ _
    rw [ih (fun j : Fin (n+1) => p j.succ) (fun j : Fin n => v j.succ)]
    constructor
    · rintro ⟨head,tail⟩ i
      exact Fin.cases head tail i
    · exact fun h => ⟨h 0,fun i => h i.succ⟩

def interpretation {m : Nat} (a : Variable m → Bool) (j : Fin (m+2)) : Prop :=
  oneHot (fun i => a (.inl i)) j ∧
    ∀ i,a (prefixVariable i)=true ↔ j.val≤i.val

private theorem choices_count {m : Nat} (a : Variable m → Bool) :
    AxisSemantics.bit (a start)+AxisSemantics.choices (values a middle)+AxisSemantics.bit (a last)=
      count (fun i : Fin (m+2) => a (.inl i)) := by
  rw [count_succ]
  change _ = AxisSemantics.bit (a start) + (List.ofFn fun i : Fin (m+1) => AxisSemantics.bit (a (.inl i.succ))).sum
  rw [List.ofFn_succ_last]
  simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,AxisSemantics.choices,values,middle,
    List.map_ofFn,Function.comp_def,last,Nat.add_assoc]
  rfl

private theorem axis_trace {m : Nat} (a : Variable m → Bool) :
    AxisSemantics.prefixes (a start) (values a middle) ↔
      ∀ i : Fin m, a (prefixVariable i.succ)=
        (a (prefixVariable i.castSucc) || a (.inl i.succ.castSucc)) := by
  simpa only [values,middle,List.map_ofFn,Function.comp_def,prefixVariable,Fin.cases_zero,Fin.cases_succ,start] using
    (trace_iff (fun i : Fin (m+1) => a (prefixVariable i)) (fun i : Fin m => a (.inl i.succ.castSucc)))

theorem model_iff {m : Nat} (a : Variable m → Bool) :
    evaluate .cnf (allocated m) a=true ↔ ∃ j,interpretation a j := by
  rw [accepted,choices_count,axis_trace,one_iff]
  constructor
  · rintro ⟨trace,⟨j,choice⟩⟩
    refine ⟨j,choice,fun i => ?_⟩
    induction i using Fin.induction with
    | zero =>
      rw [show prefixVariable (0 : Fin (m+1))=.inl 0 from rfl,choice]
      exact ⟨fun h => by rw [← h]; exact Nat.le_refl 0,fun h => Fin.ext (by
        change 0=j.val
        change j.val≤0 at h
        omega)⟩
    | succ i ih =>
      rw [trace i,Bool.or_eq_true,ih,choice]
      have eq : i.succ.castSucc=j ↔ j.val=i.val+1 :=
        ⟨fun h => (congrArg Fin.val h).symm,fun h => Fin.ext h.symm⟩
      rw [eq]
      change j.val≤i.val ∨ j.val=i.val+1 ↔ j.val≤i.val+1
      omega
  · rintro ⟨j,choice,prefixes⟩
    refine ⟨fun i => ?_,⟨j,choice⟩⟩
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true,prefixes,prefixes,choice]
    have eq : i.succ.castSucc=j ↔ j.val=i.val+1 :=
      ⟨fun h => (congrArg Fin.val h).symm,fun h => Fin.ext h.symm⟩
    rw [eq]
    change j.val≤i.val+1 ↔ j.val≤i.val ∨ j.val=i.val+1
    omega

def word {m : Nat} (j : Fin (m+2)) : Variable m → Bool
  | .inl i => decide (i=j)
  | .inr i => decide (j.val≤i.val+1)

theorem word_interpreted {m : Nat} (j : Fin (m+2)) : interpretation (word j) j := by
  refine ⟨fun i => by simp [word],fun i => ?_⟩
  refine Fin.cases ?_ (fun t => ?_) i
  · simp [prefixVariable,word,eq_comm]
  · simp [prefixVariable,word]

theorem unique_word {m : Nat} (a : Variable m → Bool) (j : Fin (m+2)) (good : interpretation a j) :
    a=word j := by
  funext i
  cases i with
  | inl i => exact Bool.eq_iff_iff.mpr ((good.1 i).trans ((word_interpreted j).1 i).symm)
  | inr i =>
    exact Bool.eq_iff_iff.mpr ((good.2 i.succ).trans ((word_interpreted j).2 i.succ).symm)

def selected {m : Nat} (a : Variable m → Bool) (accepted : evaluate .cnf (allocated m) a=true) : Fin (m+2) :=
  (GridSelection.earliest (fun i => a (.inl i)) (by
    obtain ⟨i,good⟩ := (model_iff a).mp accepted
    exact ⟨i,(good.1 i).mpr rfl⟩)).val

theorem selected_interpreted {m : Nat} (a : Variable m → Bool)
    (accepted : evaluate .cnf (allocated m) a=true) : interpretation a (selected a accepted) := by
  obtain ⟨i,good⟩ := (model_iff a).mp accepted
  have hot : a (.inl (selected a accepted))=true := by
    unfold selected
    exact (GridSelection.earliest (fun i : Fin (m+2) => a (.inl i)) _).property.1
  rw [(good.1 _).mp hot]
  exact good

end NPFormal.AxisModels
