import DeletionClauseLogic
import NPFormal.ClauseCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionBlockerOptimum
open GadgetSubstitution DeletionLogic

abbrev Supports (n : Nat) := List (List (Fin n))

structure Antichain {n : Nat} (gs : Supports n) : Prop where
  distinct : gs.Nodup
  simple : ∀ g∈gs,g.Nodup
  minimal : ∀ g∈gs,∀ h∈gs,h⊆g → h=g

def clauses {n : Nat} (gs : Supports n) : Formula (Fin n) :=
  gs.map (List.map (fun i => ⟨i,false⟩))

def accepts {n : Nat} (gs : Supports n) (w : Fin n → Bool) : Prop :=
  ∀ g∈gs,∃ i∈g,w i=false

theorem clause_semantics {n : Nat} (gs : Supports n) (w : Fin n → Bool) :
    evaluate .cnf (clauses gs) w=true ↔ accepts gs w := by
  simp only [clauses,accepts,evaluate,rowTruth,List.all_map,List.all_eq_true,List.map_map,
    Function.comp_def,Signed.eval,Bool.false_eq_true,ite_false,List.any_map,id_eq,List.any_eq_true,Bool.not_eq_true']

def mask {n : Nat} (xs : List (Fin n)) (i : Fin n) : Bool := decide (i∈xs)

theorem absent_good {n : Nat} {gs : Supports n} (valid : Antichain gs) {g : List (Fin n)}
    (used : g∈gs) {i : Fin n} (seen : i∈g) : accepts gs (mask (g.erase i)) := by
  intro h member
  apply Classical.byContradiction
  intro bad
  have all : h⊆g.erase i := by
    intro j present
    by_cases kept : j∈g.erase i
    · exact kept
    · exact False.elim (bad ⟨j,present,by simp [mask,kept]⟩)
  have same := valid.minimal g used h member (fun _ v => List.erase_subset (all v))
  have no := (List.Nodup.mem_erase_iff (valid.simple g used)).mp (all (same.symm ▸ seen))
  exact no.1 rfl

theorem rejected {n : Nat} {gs : Supports n} {g : List (Fin n)} (used : g∈gs) :
    ¬accepts gs (mask g) := by
  intro h
  obtain ⟨i,hit,bad⟩ := h g used
  simp [mask,hit] at bad

def rejectingRow {n : Nat} {gs : Supports n} (f : Formula (Fin n))
    (meaning : ∀ w,evaluate .cnf f w=true ↔ accepts gs w) (g : {g // g∈gs}) :
    {r : List (Wire n) // r∈f ∧ r.any (fun l => l.eval (mask g.val))=false} := by
  let check := fun r : List (Wire n) => !(r.any (fun l => l.eval (mask g.val)))
  cases result : f.find? check with
  | some r =>
    have hit : check r=true := List.find?_some result
    exact ⟨r,List.mem_of_find?_eq_some result,by simpa only [check,Bool.not_eq_true'] using hit⟩
  | none =>
    exfalso
    have all : evaluate .cnf f (mask g.val)=true := List.all_eq_true.mpr (fun r member => by
      have kept := List.find?_eq_none.mp result r member
      simpa [evaluate,rowTruth,List.any_map,Function.comp_def,check] using kept)
    exact rejected g.property ((meaning _).mp all)

theorem required {n : Nat} {gs : Supports n} (valid : Antichain gs) (f : Formula (Fin n))
    (meaning : ∀ w,evaluate .cnf f w=true ↔ accepts gs w) (g : {g // g∈gs})
    (r : List (Wire n)) (member : r∈f) (fails : r.any (fun l => l.eval (mask g.val))=false)
    (i : Fin n) (inSupport : i∈g.val) : (⟨i,false⟩ : Wire n)∈r := by
  have small := (meaning _).mpr (absent_good valid g.property inSupport)
  have yes : r.any (fun l => l.eval (mask (g.val.erase i)))=true := by
    simpa only [rowTruth,List.any_map,Function.comp_def,id_eq] using (List.all_eq_true.mp small r member)
  obtain ⟨⟨j,b⟩,inRow,ok⟩ := List.any_eq_true.mp yes
  have no : (⟨j,b⟩ : Wire n).eval (mask g.val)=false := by
    cases v : (⟨j,b⟩ : Wire n).eval (mask g.val)
    · rfl
    · have impossible : r.any (fun l => l.eval (mask g.val))=true := List.any_eq_true.mpr ⟨_,inRow,v⟩
      rw [fails] at impossible
      cases impossible
  have erased := List.Nodup.mem_erase_iff (valid.simple g.val g.property) (a:=j) (b:=i)
  by_cases eq : j=i
  · subst j
    cases b <;> simp_all [Signed.eval,mask]
  · have value : mask (g.val.erase i) j=mask g.val j := by simp [mask,erased,eq]
    simp only [Signed.eval,value] at no ok
    rw [no] at ok
    cases ok

theorem rejection_length {n : Nat} {gs : Supports n} (valid : Antichain gs) (f : Formula (Fin n))
    (meaning : ∀ w,evaluate .cnf f w=true ↔ accepts gs w) (g : {g // g∈gs}) :
    g.val.length≤(rejectingRow f meaning g).val.length := by
  let r := rejectingRow f meaning g
  have contained : g.val ⊆ r.val.map Signed.var := fun _ member =>
    List.mem_map.mpr ⟨_,required valid f meaning g r.val r.property.1 r.property.2 _ member,rfl⟩
  simpa only [List.length_map] using (valid.simple g.val g.property).length_le_of_subset contained

theorem rejection_injective {n : Nat} {gs : Supports n} (valid : Antichain gs) (f : Formula (Fin n))
    (meaning : ∀ w,evaluate .cnf f w=true ↔ accepts gs w) :
    Function.Injective (fun g : {g // g∈gs} => (rejectingRow f meaning g).val) := by
  intro g h equal
  apply Subtype.ext
  apply valid.minimal h.val h.property g.val g.property
  intro i inside
  have force := required valid f meaning g _ (rejectingRow f meaning g).property.1
    (rejectingRow f meaning g).property.2 i inside
  change (rejectingRow f meaning g).val=(rejectingRow f meaning h).val at equal
  rw [equal] at force
  by_cases found : i∈h.val
  · exact found
  · have bad : (rejectingRow f meaning h).val.any (fun l => l.eval (mask h.val))=true :=
      List.any_eq_true.mpr ⟨⟨i,false⟩,force,by simp [Signed.eval,mask,found]⟩
    rw [(rejectingRow f meaning h).property.2] at bad
    cases bad

theorem weighted_subset {A : Type} [BEq A] [LawfulBEq A] (w : A → Nat) {xs ys : List A}
    (distinct : xs.Nodup) (subset : xs⊆ys) : (xs.map w).sum≤(ys.map w).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a rest ih =>
    have found := subset (List.mem_cons_self : a∈a::rest)
    have inv := List.nodup_cons.mp distinct
    have lower := ih inv.2 (ys:=ys.erase a) (by
      intro b member
      have neq : b≠a := fun same => inv.1 (same ▸ member)
      exact (List.mem_erase_of_ne neq).mpr (subset (List.mem_cons_of_mem _ member)))
    have reorder := ((List.perm_cons_erase found).map w).sum_nat
    simp only [List.map_cons,List.sum_cons] at reorder ⊢
    omega

theorem size_minimum {n : Nat} {gs : Supports n} (valid : Antichain gs) (f : Formula (Fin n))
    (meaning : ∀ w,evaluate .cnf f w=true ↔ accepts gs w) :
    (clauses gs).length≤f.length ∧ ((clauses gs).map List.length).sum≤(f.map List.length).sum ∧
    ClauseCosts.width (clauses gs)≤ClauseCosts.width f := by
  let chosen := gs.attach.map (fun g => (rejectingRow f meaning g).val)
  have original : (gs.attach.map Subtype.val).Nodup := by simpa using valid.distinct
  have distinct : gs.attach.Nodup := (List.pairwise_map.mp original).imp (fun h eq => h (congrArg Subtype.val eq))
  have fresh : chosen.Nodup := distinct.map _ (fun _ _ h eq => h (rejection_injective valid f meaning eq))
  have sub : chosen⊆f := by
    intro r found
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp found
    exact (rejectingRow f meaning g).property.1
  have count := fresh.length_le_of_subset sub
  letI : BEq (Wire n) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Wire n) := {eq_of_beq := of_decide_eq_true, rfl := decide_eq_true rfl}
  have cost := weighted_subset List.length fresh sub
  have paired : (gs.attach.map (fun g => g.val.length)).sum≤(chosen.map List.length).sum := by
    change _≤((gs.attach.map (fun g => (rejectingRow f meaning g).val)).map List.length).sum
    rw [List.map_map]
    induction gs.attach with
    | nil => exact Nat.le_refl 0
    | cons g rest ih => exact Nat.add_le_add (rejection_length valid f meaning g) ih
  refine ⟨by simpa [clauses,chosen] using count,?_,?_⟩
  · have shape : (gs.attach.map (fun g => g.val.length))=gs.map List.length := by
      have mapped := congrArg (List.map List.length) (List.attach_map_subtype_val gs)
      simpa only [List.map_map,Function.comp_def] using mapped
    rw [shape] at paired
    simpa [clauses,List.map_map,Function.comp_def] using Nat.le_trans paired cost
  · apply (ClauseCosts.width_le _ _).mpr
    intro r hr
    obtain ⟨g,member,rfl⟩ := List.mem_map.mp hr
    let pick := rejectingRow f meaning ⟨g,member⟩
    have large : g.length≤pick.val.length := rejection_length valid f meaning ⟨g,member⟩
    have bound : pick.val.length≤ClauseCosts.width f :=
      (ClauseCosts.width_le f _).mp (Nat.le_refl _) _ pick.property.1
    simpa only [List.length_map] using Nat.le_trans large bound

end NPFormal.DeletionBlockerOptimum
