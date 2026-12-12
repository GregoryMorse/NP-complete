import AnchorArcMask

namespace NPFormal.AnchorPairContracts

abbrev Mask (A : Type) := A → Bool × Bool

def orientations {A : Type} (m : Mask A) (u v : A) : Nat :=
  ((m u).1 && (m v).2).toNat + ((m v).1 && (m u).2).toNat

def Decision {A : Type} (row : List A) (m : Mask A) : Prop :=
  ∀ u ∈ row, ∀ v ∈ row, u ≠ v → 0 < orientations m u v

def Exact {A : Type} (row : List A) (m : Mask A) : Prop :=
  ∀ u ∈ row, ∀ v ∈ row, u ≠ v → orientations m u v = 1

def Strict {A : Type} (row : List A) (m : Mask A) : Prop :=
  ∀ u ∈ row, ∀ v ∈ row, u ≠ v → 1 < orientations m u v

def missingOut {A : Type} (row : List A) (m : Mask A) : List A :=
  row.filter (fun v => !(m v).1)

def missingIn {A : Type} (row : List A) (m : Mask A) : List A :=
  row.filter (fun v => !(m v).2)

def both {A : Type} (row : List A) (m : Mask A) : List A :=
  row.filter (fun v => (m v).1 && (m v).2)

theorem other_exists {A : Type} (row : List A) (unique : row.Nodup) (room : 2 ≤ row.length)
    (u : A) : ∃ v ∈ row, u ≠ v := by
  classical
  rcases row with _ | ⟨x, row⟩
  · simp at room
  rcases row with _ | ⟨y, tail⟩
  · simp at room
  have diff : x ≠ y := by
    intro same
    have no := (List.nodup_cons.mp unique).1
    exact no (by simp [same])
  by_cases same : u = x
  · exact ⟨y, by simp, fun eq => diff (same.symm.trans eq)⟩
  · exact ⟨x, by simp, same⟩

private theorem at_most_one {A : Type} (row : List A) (unique : row.Nodup)
    (same : ∀ u ∈ row, ∀ v ∈ row, u = v) : row.length ≤ 1 := by
  rcases row with _ | ⟨u, row⟩
  · simp
  rcases row with _ | ⟨v, row⟩
  · simp
  have eq := same u (by simp) v (by simp)
  have no := (List.nodup_cons.mp unique).1
  exact (no (by simp [eq])).elim

theorem decision_has_direction {A : Type} (row : List A) (m : Mask A)
    (unique : row.Nodup) (room : 2 ≤ row.length) (ok : Decision row m) :
    ∀ u ∈ row, (m u).1 = true ∨ (m u).2 = true := by
  intro u mem
  obtain ⟨v, inside, diff⟩ := other_exists row unique room u
  have necessary := ok u mem v inside diff
  cases out : (m u).1 <;> cases incoming : (m u).2 <;>
    simp [orientations, out, incoming] at necessary ⊢

theorem decision_at_most_two_deletions {A : Type} (row : List A) (m : Mask A)
    (unique : row.Nodup) (ok : Decision row m) :
    (missingOut row m).length + (missingIn row m).length ≤ 2 := by
  classical
  have out : (missingOut row m).length ≤ 1 := by
    apply at_most_one _ (unique.filter _)
    intro u um v vm
    have du : u ∈ row ∧ (m u).1 = false := by simpa [missingOut] using um
    have dv : v ∈ row ∧ (m v).1 = false := by simpa [missingOut] using vm
    by_cases same : u = v
    · exact same
    · have h := ok u du.1 v dv.1 same
      simp [orientations, du.2, dv.2] at h
  have incoming : (missingIn row m).length ≤ 1 := by
    apply at_most_one _ (unique.filter _)
    intro u um v vm
    have du : u ∈ row ∧ (m u).2 = false := by simpa [missingIn] using um
    have dv : v ∈ row ∧ (m v).2 = false := by simpa [missingIn] using vm
    by_cases same : u = v
    · exact same
    · have h := ok u du.1 v dv.1 same
      simp [orientations, du.2, dv.2] at h
  omega

theorem exact_at_most_one_both {A : Type} (row : List A) (m : Mask A)
    (unique : row.Nodup) (ok : Exact row m) :
    (both row m).length ≤ 1 := by
  classical
  apply at_most_one _ (unique.filter _)
  intro u um v vm
  have du : u ∈ row ∧ (m u).1 = true ∧ (m u).2 = true := by simpa [both] using um
  have dv : v ∈ row ∧ (m v).1 = true ∧ (m v).2 = true := by simpa [both] using vm
  by_cases same : u = v
  · exact same
  · have h := ok u du.1 v dv.1 same
    simp [orientations, du.2.1, du.2.2, dv.2.1, dv.2.2] at h

theorem occupied_partition {A : Type} (row : List A) (m : Mask A)
    (occupied : ∀ u ∈ row, (m u).1 = true ∨ (m u).2 = true) :
    row.length = (missingOut row m).length + (missingIn row m).length + (both row m).length := by
  induction row with
  | nil => simp [missingOut, missingIn, both]
  | cons u tail ih =>
    have here := occupied u (by simp)
    have rest := ih (fun v hv => occupied v (List.mem_cons_of_mem u hv))
    cases out : (m u).1 <;> cases incoming : (m u).2 <;>
      simp [out, incoming] at here <;>
      simp [missingOut, missingIn, both, out, incoming] at rest ⊢ <;> omega

theorem exact_degree_bound {A : Type} (row : List A) (m : Mask A)
    (unique : row.Nodup) (room : 2 ≤ row.length) (ok : Exact row m) : row.length ≤ 3 := by
  have decision : Decision row m := by
    intro u um v vm uv
    rw [ok u um v vm uv]
    decide
  have deletions := decision_at_most_two_deletions row m unique decision
  have doubles := exact_at_most_one_both row m unique ok
  have part := occupied_partition row m (decision_has_direction row m unique room decision)
  omega

theorem strict_full {A : Type} (row : List A) (m : Mask A)
    (unique : row.Nodup) (room : 2 ≤ row.length) (ok : Strict row m) :
    ∀ u ∈ row, m u = (true,true) := by
  intro u inside
  obtain ⟨v, mem, diff⟩ := other_exists row unique room u
  have req := ok u inside v mem diff
  cases out : (m u).1 <;> cases incoming : (m u).2 <;>
    cases vout : (m v).1 <;> cases vin : (m v).2 <;>
    simp [orientations, out, incoming, vout, vin, Prod.ext_iff] at req ⊢

end NPFormal.AnchorPairContracts
