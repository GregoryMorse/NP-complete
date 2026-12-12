import TripleBridge

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TripleCompact
open TripleBridge

def oppositeRows {n : Nat} (exact : Bool) (remaining : Literal n) : List (List (Literal n)) :=
  if exact then [[negate remaining]] else []

def duplicateRows {n : Nat} (exact : Bool) (a c : Literal n) : List (List (Literal n)) :=
  if exact then [[negate a],[c]] else [[a,c],[negate a,negate c]]

def aliasRows {n : Nat} (exact : Bool) (a b c : Literal n) : List (List (Literal n)) :=
  if a = negate b then oppositeRows exact c
  else if a = c then [[]]
  else if a = negate c then oppositeRows exact a
  else duplicateRows exact a c

def localRows {n : Nat} (exact : Bool) (t : Triple n) : List (List (Literal n)) :=
  if t.first.index = t.second.index then aliasRows exact t.first t.second t.third
  else if t.first.index = t.third.index then aliasRows exact t.first t.third t.second
  else if t.second.index = t.third.index then aliasRows exact t.second t.third t.first
  else TripleBridge.localRows exact t

private theorem decide_same {n : Nat} {a b : Literal n} (same : a.index = b.index) :
    a = b ∨ a = negate b := by
  obtain ⟨i,s⟩ := a
  obtain ⟨j,t⟩ := b
  change i = j at same
  subst j
  cases s <;> cases t
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem swapLast (exact a b c : Bool) :
    truth exact a c b = truth exact a b c := by cases exact <;> cases a <;> cases b <;> cases c <;> decide

private theorem rotate (exact a b c : Bool) :
    truth exact b c a = truth exact a b c := by cases exact <;> cases a <;> cases b <;> cases c <;> decide

private theorem opposite_truth {n : Nat} (exact : Bool) (w : Fin n → Bool) (a c : Literal n) :
    satisfied n w (oppositeRows exact c) = truth exact (!(a.eval w)) (a.eval w) (c.eval w) := by
  cases exact <;> cases ha : a.eval w <;> cases hc : c.eval w <;>
    simp [oppositeRows, satisfied, truth, FiniteRegions.indicator, ha, hc]

private theorem duplicate_truth {n : Nat} (exact : Bool) (w : Fin n → Bool) (a c : Literal n) :
    satisfied n w (duplicateRows exact a c) = truth exact (a.eval w) (a.eval w) (c.eval w) := by
  cases exact <;> cases ha : a.eval w <;> cases hc : c.eval w <;>
    simp [duplicateRows, satisfied, truth, FiniteRegions.indicator, ha, hc]

private theorem alias_truth {n : Nat} (exact : Bool) (w : Fin n → Bool) (a b c : Literal n)
    (same : a.index = b.index) :
    satisfied n w (aliasRows exact a b c) = truth exact (a.eval w) (b.eval w) (c.eval w) := by
  unfold aliasRows
  split
  · next opposite =>
    rw [opposite, eval_negate]
    exact opposite_truth exact w b c
  · next notOpposite =>
    have ab : a = b := (decide_same same).resolve_right notOpposite
    rw [← ab]
    split
    · next duplicate =>
      rw [← duplicate]
      cases exact <;> cases ha : a.eval w <;> simp [satisfied, truth, FiniteRegions.indicator, ha]
    · split
      · next opposite =>
        rw [opposite, eval_negate]
        cases exact <;> cases hc : c.eval w <;>
          simp [oppositeRows, satisfied, truth, FiniteRegions.indicator, hc]
      · exact duplicate_truth exact w a c

theorem local_semantics {n : Nat} (exact : Bool) (w : Fin n → Bool) (t : Triple n) :
    satisfied n w (localRows exact t) = TripleBridge.holds exact w t := by
  unfold localRows
  split
  · next h => exact alias_truth exact w _ _ _ h
  · split
    · next h =>
      rw [alias_truth exact w _ _ _ h]
      exact swapLast exact _ _ _
    · split
      · next h =>
        rw [alias_truth exact w _ _ _ h]
        exact rotate exact _ _ _
      · exact row_semantics exact t w

def live (kind : Kind) (p : Input) : CNF :=
  ⟨p.n,p.tape.flatMap (localRows kind.exact) ++ pin p.n kind.normalized⟩

theorem live_semantics (kind : Kind) (p : Input) (w : Fin p.n → Bool) :
    (live kind p).Satisfied w ↔ accepts kind p w = true := by
  apply (PalomarBridge.satisfied_iff_all (live kind p) w).trans
  have localEq : satisfied p.n w (p.tape.flatMap (localRows kind.exact)) =
      p.tape.all (TripleBridge.holds kind.exact w) := by
    change (p.tape.flatMap _).all _ = _
    rw [List.all_flatMap]
    congr 1
    exact funext (local_semantics kind.exact w)
  change (p.tape.flatMap (localRows kind.exact) ++ pin p.n kind.normalized).all
    (fun c => c.any (fun l : Literal p.n => l.eval w)) = true ↔ _
  rw [List.all_append]
  change (satisfied p.n w (p.tape.flatMap (localRows kind.exact)) &&
    satisfied p.n w (pin p.n kind.normalized)) = true ↔ _
  rw [localEq]
  rfl

def compile (kind : Kind) (p : Input) : CNF :=
  if zeroGuard kind p then falseCNF else live kind p

def solve (kind : Kind) : ParsimoniousReduction (sourceProblem kind) satProblem where
  map p := compile kind p.val
  witnesses p := by
    cases guard : zeroGuard kind p.val
    · rw [show compile kind p.val = live kind p.val by simp [compile, guard]]
      exact (WitnessEquiv.refl _).restrict _ _ (fun w => (live_semantics kind p.val w).symm)
    · change WitnessEquiv (Solutions (sourceProblem kind) p) (Solutions satProblem (compile kind p.val))
      rw [show compile kind p.val = falseCNF by simp [compile, guard]]
      have h : TripleBridge.compile kind p.val = falseCNF := by simp [TripleBridge.compile, guard]
      exact h ▸ (TripleBridge.solve kind).witnesses p

private theorem alias_narrow {n : Nat} (exact : Bool) (a b c : Literal n) :
    ∀ r ∈ aliasRows exact a b c, r.length ≤ 3 := by
  by_cases opposite : a = negate b
  · unfold aliasRows
    rw [ite_eq_left opposite]
    cases exact <;> simp [oppositeRows]
  · unfold aliasRows
    rw [ite_eq_right opposite]
    by_cases eq : a = c
    · rw [ite_eq_left eq]
      simp
    · rw [ite_eq_right eq]
      by_cases flip : a = negate c
      · rw [ite_eq_left flip]
        cases exact <;> simp [oppositeRows]
      · rw [ite_eq_right flip]
        cases exact <;> simp [duplicateRows]

def rowSize {n : Nat} (tape : List (List (Literal n))) : Nat × Nat :=
  (tape.length,(tape.map List.length).sum)

def aliasSize {n : Nat} (exact : Bool) (a b c : Literal n) : Nat × Nat :=
  if a = negate b then if exact then (1,1) else (0,0)
  else if a = c then (1,0)
  else if a = negate c then if exact then (1,1) else (0,0)
  else if exact then (2,2) else (2,4)

def predicted {n : Nat} (exact : Bool) (t : Triple n) : Nat × Nat :=
  if t.first.index = t.second.index then aliasSize exact t.first t.second t.third
  else if t.first.index = t.third.index then aliasSize exact t.first t.third t.second
  else if t.second.index = t.third.index then aliasSize exact t.second t.third t.first
  else if exact then (4,9) else (2,6)

private theorem alias_size {n : Nat} (exact : Bool) (a b c : Literal n) :
    rowSize (aliasRows exact a b c) = aliasSize exact a b c := by
  by_cases opposite : a = negate b
  · unfold aliasRows aliasSize
    rw [ite_eq_left opposite, ite_eq_left opposite]
    cases exact <;> rfl
  · unfold aliasRows aliasSize
    rw [ite_eq_right opposite, ite_eq_right opposite]
    by_cases eq : a = c
    · rw [ite_eq_left eq, ite_eq_left eq]
      rfl
    · rw [ite_eq_right eq, ite_eq_right eq]
      by_cases flip : a = negate c
      · rw [ite_eq_left flip, ite_eq_left flip]
        cases exact <;> rfl
      · rw [ite_eq_right flip, ite_eq_right flip]
        cases exact <;> rfl

theorem row_parameters {n : Nat} (exact : Bool) (t : Triple n) :
    rowSize (localRows exact t) = predicted exact t := by
  by_cases left : t.first.index = t.second.index
  · unfold localRows predicted
    rw [ite_eq_left left, ite_eq_left left]
    exact alias_size exact _ _ _
  · unfold localRows predicted
    rw [ite_eq_right left, ite_eq_right left]
    by_cases middle : t.first.index = t.third.index
    · rw [ite_eq_left middle, ite_eq_left middle]
      exact alias_size exact _ _ _
    · rw [ite_eq_right middle, ite_eq_right middle]
      by_cases right : t.second.index = t.third.index
      · rw [ite_eq_left right, ite_eq_left right]
        exact alias_size exact _ _ _
      · rw [ite_eq_right right, ite_eq_right right]
        cases exact <;> rfl

def total {n : Nat} (rows : List (Triple n)) (exact : Bool) : Nat × Nat :=
  ((rows.map (fun t => (predicted exact t).1)).sum,(rows.map (fun t => (predicted exact t).2)).sum)

theorem total_parameters {n : Nat} (rows : List (Triple n)) (exact : Bool) :
    rowSize (rows.flatMap (localRows exact)) = total rows exact := by
  induction rows with
  | nil => rfl
  | cons t ts ih =>
      have a := congrArg Prod.fst (row_parameters exact t)
      have b := congrArg Prod.snd (row_parameters exact t)
      have c := congrArg Prod.fst ih
      have d := congrArg Prod.snd ih
      dsimp [rowSize,total] at a b c d
      simp only [rowSize,total,List.flatMap_cons,List.length_append,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons,a,b,c,d]

theorem narrow (kind : Kind) (p : Input) : ∀ c ∈ (compile kind p).clauses, c.length ≤ 3 := by
  cases guard : zeroGuard kind p
  · rw [show compile kind p = live kind p by simp [compile, guard]]
    intro c member
    rcases List.mem_append.mp member with h | h
    · obtain ⟨t, _, found⟩ := List.mem_flatMap.mp h
      unfold localRows at found
      split at found
      · exact alias_narrow _ _ _ _ c found
      · split at found
        · exact alias_narrow _ _ _ _ c found
        · split at found
          · exact alias_narrow _ _ _ _ c found
          · exact local_narrow _ _ c found
    · exact pin_narrow _ _ c h
  · rw [show compile kind p = falseCNF by simp [compile, guard]]
    intro c member
    have eq : c = [] := List.mem_singleton.mp member
    subst c
    exact Nat.zero_le _

def three (kind : Kind) : ParsimoniousReduction (sourceProblem kind) NumericRoutes.threeSatProblem where
  map p := ⟨compile kind p.val, narrow kind p.val⟩
  witnesses p := (solve kind).witnesses p

end NPFormal.TripleCompact
