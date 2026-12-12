import MaxSatBridge
import PenaltyTape
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MaxSatPenaltyRows
open MaxSatBridge PenaltyTape

def signed {n : Nat} (args : List (Literal n)) : List (Wire n) :=
  args.map fun l => ⟨l.index,l.positive⟩

theorem signed_hit {n : Nat} (row : List (Literal n)) (penalty : Option Nat) (w : Fin n → Bool) :
    (Row.mk (signed row) penalty).hit w=hit w row := by
  have same (l : Literal n) : (GadgetSubstitution.Signed.mk l.index l.positive).eval w=l.eval w := by
    cases l with | mk v p => cases p <;> rfl
  simp [Row.hit,hit,signed,List.any_map,Function.comp_def,same]

def unweightedRows (f : CNF) : List (Row f.n) :=
  f.clauses.map fun row => ⟨signed row,some 1⟩

def nonemptyCount (f : CNF) : Nat := (f.clauses.filter (fun row => !row.isEmpty)).length

theorem score_le_live (f : CNF) (w : Fin f.n → Bool) : score f w≤nonemptyCount f := by
  unfold score nonemptyCount
  induction f.clauses with
  | nil => exact Nat.le_refl 0
  | cons row rest ih =>
    cases row with
    | nil => exact ih
    | cons l ls => cases h : hit w (l::ls) <;> simp [h] <;> omega

theorem unweighted_semantics (f : CNF) (w : Fin f.n → Bool) :
    guardsOK (unweightedRows f) w=true ∧ loss (unweightedRows f) w=misses f w ∧
      mass (unweightedRows f)=f.clauses.length := by
  unfold unweightedRows misses
  induction f.clauses with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons row rest ih =>
    have h := signed_hit row (some 1) w
    have asLoss : (Row.mk (signed row) (some 1)).loss w = (if hit w row then 0 else 1) := by
      simp [Row.loss,h]
    constructor
    · simp [guardsOK,Row.guard]
    constructor
    · have step : loss ((row::rest).map (fun r => Row.mk (signed r) (some 1))) w=
          (Row.mk (signed row) (some 1)).loss w + loss (rest.map (fun r => Row.mk (signed r) (some 1))) w := rfl
      rw [step,asLoss,ih.2.1]
      cases v : hit w row <;> simp [v,Nat.add_comm]
    · simpa [mass,Nat.add_comm 1] using ih.2.2

def weightedClause (p : Weighted) (i : Fin p.tape.clauses.length) : List (Literal p.tape.n) :=
  p.tape.clauses.get i

def fixedRow (p : Weighted) (i : Fin p.tape.clauses.length) : Nat :=
  if !p.hard i && (weightedClause p i).isEmpty then p.weights i else 0

def varyingRow (p : Weighted) (i : Fin p.tape.clauses.length) : Nat :=
  if !p.hard i && !(weightedClause p i).isEmpty then p.weights i else 0

def varyingLoss (p : Weighted) (w : Fin p.tape.n → Bool) (i : Fin p.tape.clauses.length) :=
  if hit w (weightedClause p i) then 0 else varyingRow p i

def baseline (p : Weighted) := ((List.finRange p.tape.clauses.length).map (fixedRow p)).sum
def ceiling (p : Weighted) := ((List.finRange p.tape.clauses.length).map (varyingRow p)).sum
def variableCost (p : Weighted) (w : Fin p.tape.n → Bool) :=
  ((List.finRange p.tape.clauses.length).map (varyingLoss p w)).sum
def hardEmpty (p : Weighted) :=
  (List.finRange p.tape.clauses.length).any (fun i => p.hard i && (weightedClause p i).isEmpty)

theorem hard_impossible (p : Weighted) (w : Fin p.tape.n → Bool) (yes : hardEmpty p=true)
    (valid : weightedAccepts p w) : False := by
  obtain ⟨i,_,bad⟩ := List.any_eq_true.mp yes
  have ⟨isHard,empty⟩ : p.hard i=true ∧ (weightedClause p i).isEmpty=true := by
    simpa only [Bool.and_eq_true] using bad
  have passes := valid.1 i isHard
  change hit w (weightedClause p i)=true at passes
  rw [List.isEmpty_iff.mp empty] at passes
  cases passes

theorem split_row (p : Weighted) (w : Fin p.tape.n → Bool) (i : Fin p.tape.clauses.length) :
    (if p.hard i || hit w (weightedClause p i) then 0 else p.weights i)=
      fixedRow p i+varyingLoss p w i := by
  by_cases empty : (weightedClause p i).isEmpty
  · have noHit : hit w (weightedClause p i)=false := by simp [List.isEmpty_iff.mp empty,hit]
    cases flag : p.hard i <;> simp [fixedRow,varyingLoss,varyingRow,flag,empty,noHit]
  · cases flag : p.hard i <;> cases hits : hit w (weightedClause p i) <;>
      simp [fixedRow,varyingLoss,varyingRow,flag,empty,hits]

theorem split_score (p : Weighted) (w : Fin p.tape.n → Bool) :
    softCost p w=baseline p+variableCost p w := by
  unfold softCost baseline variableCost
  change ((List.finRange p.tape.clauses.length).map
    (fun i => if p.hard i || hit w (weightedClause p i) then 0 else p.weights i)).sum=_
  induction List.finRange p.tape.clauses.length with
  | nil => rfl
  | cons i rest ih => simp only [List.map_cons,List.sum_cons,ih,split_row p w i]; omega

theorem variable_le_ceiling (p : Weighted) (w : Fin p.tape.n → Bool) : variableCost p w≤ceiling p := by
  unfold variableCost ceiling
  induction List.finRange p.tape.clauses.length with
  | nil => exact Nat.le_refl 0
  | cons i rest ih =>
    have le : varyingLoss p w i≤varyingRow p i := by cases h : hit w (weightedClause p i) <;> simp [varyingLoss,h]
    exact Nat.add_le_add le ih

def weightedJob (p : Weighted) (active : Bool) (i : Fin p.tape.clauses.length) : Option (Row p.tape.n) :=
  let args := signed (weightedClause p i)
  if p.hard i then some ⟨args,none⟩
  else if active && (varyingRow p i != 0) then some ⟨args,some (varyingRow p i)⟩
  else none

theorem job_guard (p : Weighted) (active : Bool) (i : Fin p.tape.clauses.length) (w : Fin p.tape.n → Bool) :
    guardsOK (weightedJob p active i).toList w=(if p.hard i then hit w (weightedClause p i) else true) := by
  cases h : p.hard i <;> cases a : active && (varyingRow p i != 0) <;>
    simp [weightedJob,h,a,guardsOK,Row.guard,signed_hit]

theorem job_loss (p : Weighted) (active : Bool) (i : Fin p.tape.clauses.length) (w : Fin p.tape.n → Bool) :
    loss (weightedJob p active i).toList w=(if active then varyingLoss p w i else 0) := by
  by_cases zero : varyingRow p i=0
  · cases h : p.hard i <;> cases hitWord : hit w (weightedClause p i) <;>
      simp [weightedJob,h,loss,Row.loss,signed_hit,hitWord,varyingLoss,zero]
  · have soft : p.hard i=false := by
      cases h : p.hard i
      · rfl
      · exact False.elim (zero (by simp [varyingRow,h]))
    cases active <;> cases hitWord : hit w (weightedClause p i) <;>
      simp [weightedJob,soft,zero,loss,Row.loss,signed_hit,hitWord,varyingLoss]

def weightedRows (p : Weighted) (active : Bool) : List (Row p.tape.n) :=
  (List.finRange p.tape.clauses.length).filterMap (weightedJob p active)

theorem filterMap_head {A B : Type} (f : A → Option B) (a : A) (rest : List A) :
    (a::rest).filterMap f=(f a).toList++rest.filterMap f := by cases h : f a <;> simp [h]

theorem weighted_guard (p : Weighted) (active : Bool) (w : Fin p.tape.n → Bool) :
    guardsOK (weightedRows p active) w=true ↔ ∀ i,p.hard i=true → hit w (p.tape.clauses.get i)=true := by
  have follows (xs : List (Fin p.tape.clauses.length)) :
      guardsOK (xs.filterMap (weightedJob p active)) w=
        xs.all (fun i => if p.hard i then hit w (weightedClause p i) else true) := by
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      rw [filterMap_head]
      change (guardsOK ((weightedJob p active i).toList++rest.filterMap (weightedJob p active)) w)=_
      simp only [guardsOK,List.all_append] at ih ⊢
      rw [ih]
      change (guardsOK (weightedJob p active i).toList w && _) = _
      rw [job_guard]
      rfl
  rw [weightedRows,follows,List.all_eq_true]
  constructor
  · intro all i h
    simpa [weightedClause,h] using all i (List.mem_finRange i)
  · intro all i _
    by_cases h : p.hard i=true
    · simpa [weightedClause,h] using all i h
    · simp [h]

theorem weighted_loss (p : Weighted) (active : Bool) (w : Fin p.tape.n → Bool) :
    loss (weightedRows p active) w=(if active then variableCost p w else 0) := by
  unfold weightedRows variableCost
  induction List.finRange p.tape.clauses.length with
  | nil => cases active <;> rfl
  | cons i rest ih =>
    rw [filterMap_head]
    have each := job_loss p active i w
    change loss ((weightedJob p active i).toList++rest.filterMap (weightedJob p active)) w=_
    simp only [loss,List.map_append,List.sum_append] at each ih ⊢
    rw [each,ih]
    cases active <;> rfl

end NPFormal.MaxSatPenaltyRows
