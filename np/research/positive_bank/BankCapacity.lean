import ExactOnePositiveMinimum

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace PositiveBank
open NPFormal.ExactOnePositiveMinimum

variable {n r q : Nat}
abbrev Bank (n r q : Nat) := List (Row n r q)
abbrev Data (n : Nat) := Fin n → Bool

def Accepts (bs : Bank n r q) (owner : Fin r → Fin n) (x : Data n) (a : Data q) :=
  ∀ row ∈ bs, holds row (lift owner a x) = true

/-- Auxiliary values may be chosen separately for every assignment. -/
structure Implements (bs : Bank n r q) (owner : Fin r → Fin n) : Prop where
  total : ∀ x, ∃ a, Accepts bs owner x a
  correct : Collapses bs owner

def Strict (bs : Bank n r q) (owner : Fin r → Fin n) :=
  ∀ x, ∃ a b, Accepts bs owner x a ∧ Accepts bs owner x b ∧ a ≠ b

def decoy : Slot n r q → Bool
  | .reference _ => true
  | _ => false

def ports (row : Row n r q) := row.slots.filter (fun v => !decoy v)

variable {bs : Bank n r q} {owner : Fin r → Fin n}

theorem obstruction (ok : Implements bs owner) (pos : 0 < r) :
    ∃ row ∈ bs, holds row decoy = false := by
  apply Classical.byContradiction
  intro absent
  have all (row : Row n r q) (mem : row ∈ bs) : holds row decoy = true := by
    cases e : holds row decoy
    · exact (absent ⟨row,mem,e⟩).elim
    · rfl
  have bad := ok.correct decoy all ⟨0,pos⟩
  contradiction

theorem capacity (ok : Implements bs owner) (row : Row n r q) (mem : row ∈ bs) :
    (ports row).length + (if holds row decoy then 0 else 1) ≤ 2 := by
  obtain ⟨lo,loSat⟩ := ok.total (fun _ => false)
  obtain ⟨hi,hiSat⟩ := ok.total (fun _ => true)
  have low := loSat row mem
  have high := hiSat row mem
  have valid : NPFormal.ExactOneTerminals.triple true false false = true ∧
      NPFormal.ExactOneTerminals.triple false true false = true ∧
      NPFormal.ExactOneTerminals.triple false false true = true := by decide
  have invalid : NPFormal.ExactOneTerminals.triple true true false = false ∧
      NPFormal.ExactOneTerminals.triple true false true = false ∧
      NPFormal.ExactOneTerminals.triple false true true = false ∧
      NPFormal.ExactOneTerminals.triple true true true = false := by decide
  obtain ⟨a,b,c⟩ := row
  cases a <;> cases b <;> cases c <;>
    simp only [ports,Row.slots,List.filter_cons,List.filter_nil,decoy,holds,lift,
      Bool.not_false,Bool.not_true,valid.1,valid.2.1,valid.2.2,invalid.1,invalid.2.1,invalid.2.2.1,invalid.2.2.2,
      ite_true,Bool.false_eq_true,ite_false,List.length_nil,List.length_cons] at low high ⊢ <;>
    first | contradiction | omega

private theorem covers (ok : Implements bs owner) (j : Fin r) :
    Slot.retained (owner j) ∈ bs.flatMap ports ∧ Slot.complement j ∈ bs.flatMap ports := by
  classical
  obtain ⟨aux,sat⟩ := ok.total (fun _ => false)
  let w := lift owner aux (fun _ => false)
  have must (v : Slot n r q) (data : decoy v = false)
      (bad : let f := fun u => if u = v then !(w u) else w u
             f (.complement j) ≠ !(f (.retained (owner j)))) :
      v ∈ bs.flatMap ports := by
    apply Classical.byContradiction
    intro absent
    let f := fun u => if u = v then !(w u) else w u
    apply bad
    apply ok.correct f
    intro row mem
    have same (u : Slot n r q) (hu : u ∈ row.slots) : f u = w u := by
      have ne : u ≠ v := by
        intro eq
        subst u
        exact absent (List.mem_flatMap.mpr ⟨row,mem,List.mem_filter.mpr ⟨hu, by simp [data]⟩⟩)
      simp [f,ne]
    unfold holds
    rw [same _ (by simp [Row.slots]),same _ (by simp [Row.slots]),same _ (by simp [Row.slots])]
    exact sat row mem
  exact ⟨must _ rfl (by simp [w,lift]),must _ rfl (by simp [w,lift])⟩

private theorem distinct {α β : Type} {xs : List α} (d : xs.Nodup) {f : α → β}
    (inj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  exact List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} ne same => ne (inj a b same)) d)

/-- Both endpoints of each complement must occur. An all-reference-true
decoy must fail somewhere. Its rejecting row has at most one data port. -/
theorem row_bound (ok : Implements bs owner) (pos : 0 < r)
    (inj : ∀ i j, owner i = owner j → i = j) : r+1 ≤ bs.length := by
  let left : Fin r → Slot n r q := fun i => .retained (owner i)
  let right : Fin r → Slot n r q := fun i => .complement i
  let labels := ((List.finRange r).map left ++ (List.finRange r).map right)
  have nd : labels.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨distinct (List.nodup_finRange _) (fun i j eq => inj i j (Slot.retained.inj eq)),
      distinct (List.nodup_finRange _) (fun i j eq => Slot.complement.inj eq),?_⟩
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    intro h
    contradiction
  have sub : labels ⊆ bs.flatMap ports := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact (covers ok i).1
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact (covers ok i).2
  have lower := nd.length_le_of_subset sub
  simp only [labels,List.length_append,List.length_map,List.length_finRange] at lower
  obtain ⟨a,ma,reject⟩ := obstruction ok pos
  have bound (ls : Bank n r q) (inc : ls ⊆ bs) :
      (ls.flatMap ports).length ≤ 2*ls.length ∧
      (a ∈ ls → (ls.flatMap ports).length < 2*ls.length) := by
    induction ls with
    | nil => simp
    | cons h t ih =>
      have tail := ih (fun _ mem => inc (List.mem_cons_of_mem _ mem))
      have price := capacity ok h (inc List.mem_cons_self)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.mem_cons]
      refine ⟨by omega,?_⟩
      rintro (rfl | present)
      · rw [reject] at price
        simp at price
        omega
      · have := tail.2 present
        omega
  have top := (bound bs (fun _ h => h)).2 ma
  omega

end PositiveBank
