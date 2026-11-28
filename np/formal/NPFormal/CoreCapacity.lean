import NPFormal.RetainedCores
set_option linter.unusedSimpArgs false
namespace NPFormal.CoreCapacity
open MinimalCores GadgetSubstitution

theorem pair_sublist {C : Type} (rows : List C) (a b : C) (ha : a ∈ rows) (hb : b ∈ rows) :
    [a,b].Sublist rows ∨ [b,a].Sublist rows ∨ a=b := by
  induction rows with
  | nil => simp at ha
  | cons c rows ih =>
    rcases List.mem_cons.mp ha with ac | aTail
    · rcases List.mem_cons.mp hb with bc | bTail
      · exact Or.inr (Or.inr (ac.trans bc.symm))
      · subst a
        exact Or.inl (List.Sublist.cons_cons _ (List.singleton_sublist.mpr bTail))
    · rcases List.mem_cons.mp hb with bc | bTail
      · subst b
        exact Or.inr (Or.inl (List.Sublist.cons_cons _ (List.singleton_sublist.mpr aTail)))
      · rcases ih aTail bTail with ab | ba | eq
        · exact Or.inl (List.Sublist.cons _ ab)
        · exact Or.inr (Or.inl (List.Sublist.cons _ ba))
        · exact Or.inr (Or.inr eq)

/-- Two constraints covering every world bound a minimal core by two rows.
    The two chosen rows may be equal and constraint occurrences may repeat. -/
theorem pair_cover {C W : Type} (holds : C → W → Bool) (rows : List C)
    (minimal : Minimal holds rows) (a b : C) (ha : a ∈ rows) (hb : b ∈ rows)
    (cover : ∀ w, holds a w=false ∨ holds b w=false) : rows.length≤2 := by
  apply Nat.le_of_not_gt
  intro many
  have impossible (small : List C) (sub : small.Sublist rows) (size : small.length≤2)
      (bad : Unsat holds small) : False :=
    (unsat_iff_not_sat holds small).mp bad (minimal.2 small sub (by omega))
  rcases pair_sublist rows a b ha hb with ab | ba | same
  · apply impossible [a,b] ab (by simp)
    intro w
    rcases cover w with h | h <;> simp [accepts,h]
  · apply impossible [b,a] ba (by simp)
    intro w
    rcases cover w with h | h <;> simp [accepts,h]
  · subst b
    apply impossible [a] (List.singleton_sublist.mpr ha) (by simp)
    intro w
    have h : holds a w=false := (cover w).elim id id
    simp [accepts,h]

/-- Each world must match one representative on all rows simultaneously.
    Choosing a representative separately for each row is insufficient. -/
theorem two_worlds {C W : Type} (holds : C → W → Bool) (rows : List C)
    (minimal : Minimal holds rows) (first second : W)
    (represented : ∀ w, (∀ row ∈ rows, holds row w=holds row first) ∨
      (∀ row ∈ rows, holds row w=holds row second)) : rows.length≤2 := by
  obtain ⟨a,ha,af⟩ := List.all_eq_false.mp (minimal.1 first)
  obtain ⟨b,hb,bf⟩ := List.all_eq_false.mp (minimal.1 second)
  apply pair_cover holds rows minimal a b ha hb
  intro w
  rcases represented w with left | right
  · left
    simpa [left a ha] using af
  · right
    simpa [right b hb] using bf

def represented {C W : Type} (holds : C → W → Bool) (worlds : List W) (rows : List C)
    (first second : W) : Bool :=
  worlds.all (fun w => rows.all (fun row => holds row w == holds row first) ||
    rows.all (fun row => holds row w == holds row second))

theorem represented_sound {C W : Type} (holds : C → W → Bool) (worlds : List W)
    (complete : ∀ w, w ∈ worlds) (rows : List C) (first second : W)
    (checked : represented holds worlds rows first second=true) :
    ∀ w, (∀ row ∈ rows, holds row w=holds row first) ∨ (∀ row ∈ rows, holds row w=holds row second) := by
  intro w
  have result := List.all_eq_true.mp checked w (complete w)
  simpa [List.all_eq_true] using result

theorem checked_capacity {C W : Type} (holds : C → W → Bool) (worlds : List W)
    (complete : ∀ w, w ∈ worlds) (rows : List C) (minimal : Minimal holds rows) (first second : W)
    (checked : represented holds worlds rows first second=true) : rows.length≤2 :=
  two_worlds holds rows minimal first second (represented_sound holds worlds complete rows first second checked)

theorem one_helper_independent {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h)))
    (one : RetainedCores.helperCount rows=1) :
    ∃ v : Fin h, ∀ row ∈ rows, ∀ y, RetainedCores.zeroHolds row y=
      RetainedCores.zeroHolds row (fun _ => y v) := by
  obtain ⟨v,only⟩ := List.length_eq_one_iff.mp one
  refine ⟨v,?_⟩
  intro row hr y
  apply congrArg (rowTruth .cnf)
  apply List.map_congr_left
  intro lit hl
  cases var : lit.var with
  | inl i => simp [Signed.eval,var]
  | inr i =>
    have use : RetainedCores.uses row i=true := List.any_eq_true.mpr ⟨lit,hl,by simp [var]⟩
    have active : RetainedCores.active rows i=true := List.any_eq_true.mpr ⟨row,hr,use⟩
    have member := List.mem_filter.mpr ⟨List.mem_finRange i,active⟩
    rw [only] at member
    have eq : i=v := by simpa using member
    simp [Signed.eval,var,eq]

theorem retained_helpers_two {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h)))
    (minimal : Minimal RetainedCores.zeroHolds rows) (many : 3≤rows.length) :
    2≤RetainedCores.helperCount rows := by
  apply Nat.le_of_not_gt
  intro small
  have cases : RetainedCores.helperCount rows=0 ∨ RetainedCores.helperCount rows=1 := by omega
  have cap : rows.length≤2 := by
    apply two_worlds RetainedCores.zeroHolds rows minimal (fun _ => false) (fun _ => true)
    intro y
    rcases cases with zero | one
    · left
      exact fun row hr => RetainedCores.no_helpers_independent rows zero row hr y (fun _ => false)
    · obtain ⟨v,independent⟩ := one_helper_independent rows one
      cases hv : y v with
      | false => left; intro row hr; simpa [hv] using independent row hr y
      | true => right; intro row hr; simpa [hv] using independent row hr y
  omega

end NPFormal.CoreCapacity
