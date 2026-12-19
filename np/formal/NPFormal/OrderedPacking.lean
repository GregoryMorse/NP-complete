import NPFormal.HallPrefix

set_option autoImplicit false
set_option warningAsError true

/-! Ordered covering demands. Choose one occurrence of each row.
A group is any block of rows closed under consecutive chosen starts.
The last start of each group costs an additional slot, with one
sentinel after the final real slot. -/

namespace NPFormal.OrderedPacking

variable {n g m d : Nat}

/-- A first-occurrence marker is unique even if the underlying row
has several true placements. -/
def First (x : Nat → Prop) (i : Nat) : Prop :=
  x i ∧ ∀ j, j < i → ¬ x j

theorem once {x : Nat → Prop} {i j : Nat} (hi : First x i) (hj : First x j) :
    i = j := by
  by_cases lt : i < j
  · exact False.elim (hj.2 i lt hi.1)
  by_cases gt : j < i
  · exact False.elim (hi.2 j gt hj.1)
  omega

theorem firstExists {x : Nat → Prop} (t : Nat) (hit : x t) :
    ∃ i, i ≤ t ∧ First x i := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases earlier : ∃ j, j < t ∧ x j
    · obtain ⟨j,hj,hx⟩ := earlier
      obtain ⟨i,hi,h⟩ := ih j hj hx
      exact ⟨i, by omega, h⟩
    · exact ⟨t, Nat.le_refl t, hit, fun j h a => earlier ⟨j,h,a⟩⟩

/-- Concatenating two disjoint families keeps all slots distinct. -/
theorem merge {a b k : Nat} (left : Fin a → Fin k) (right : Fin b → Fin k)
    (il : ∀ i j, left i = left j → i = j)
    (ir : ∀ i j, right i = right j → i = j)
    (apart : ∀ i j, left i ≠ right j) :
    ∃ f : Fin (a+b) → Fin k, (∀ i j, f i = f j → i = j) ∧
      ∀ i, (∃ j, f i = left j) ∨ ∃ j, f i = right j := by
  let f (i : Fin (a+b)) := if h : i.val < a then left ⟨i.val,h⟩
    else right ⟨i.val-a,by omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j he
    unfold f at he
    split at he <;> split at he
    · exact Fin.ext (congrArg (@Fin.val a) (il _ _ he))
    · exact False.elim (apart _ _ he)
    · exact False.elim (apart _ _ he.symm)
    · have h := congrArg Fin.val (ir _ _ he)
      simp only at h
      omega
  · intro i
    unfold f
    split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩

/-- Adding enough distinct idle slots to exceed capacity contradicts
Hall. With zero slack one idle suffices, with one slack two suffice. -/
theorem noOverflow (start : Fin n → Fin m) (group : Fin n → Fin g)
    (last : Fin g → Fin n)
    (unique : ∀ i j, start i = start j → i = j)
    (closed : ∀ i j, (start i).val+1 = (start j).val → group i = group j)
    (owner : ∀ h, group (last h) = h)
    (maximal : ∀ i h, group i = h → (start i).val ≤ (start (last h)).val)
    (idle : Fin d → Fin (m+1))
    (distinct : ∀ i j, idle i = idle j → i = j)
    (unused : ∀ i j, (idle i).val ≠ (start j).val)
    (unreserved : ∀ i h, (idle i).val ≠ (start (last h)).val+1)
    (size : n+g+d = m+2) : False := by
  let real (i : Fin n) : Fin (m+1) := ⟨(start i).val,by omega⟩
  let ends (h : Fin g) : Fin (m+1) := ⟨(start (last h)).val+1,by omega⟩
  have ir : ∀ i j, real i = real j → i = j :=
    fun i j he => unique i j (Fin.ext (congrArg (@Fin.val (m+1)) he))
  have ie : ∀ h k, ends h = ends k → h = k := by
    intro h k he
    have eq := congrArg Fin.val he
    simp only [ends, Nat.add_right_cancel_iff] at eq
    exact (owner h).symm.trans ((congrArg group (unique _ _ (Fin.ext eq))).trans (owner k))
  have apart : ∀ i h, real i ≠ ends h := by
    intro i h he
    have eq := congrArg Fin.val he.symm
    simp only [real,ends] at eq
    have le := maximal i h ((closed _ _ eq).symm.trans (owner h))
    omega
  obtain ⟨f,inj,range⟩ := merge real ends ir ie apart
  have fresh : ∀ i j, f i ≠ idle j := by
    intro i j he
    rcases range i with ⟨u,hu⟩ | ⟨v,hv⟩
    · exact unused j u (congrArg Fin.val (he.symm.trans hu))
    · exact unreserved j v (congrArg Fin.val (he.symm.trans hv))
  have bad := merge f idle inj distinct fresh
  rw [size] at bad
  obtain ⟨w,hw,_⟩ := bad
  exact HallPrefix.deficit (m+1) w hw

/-- For four letters the only lag-two continuation outside the
completed rotation class of abcd is bcad. Three such transitions
return to the same entry word. -/
def nextRun {α : Type} (w : α × α × α × α) : α × α × α × α :=
  (w.2.1, w.2.2.1, w.1, w.2.2.2)

theorem revisit {α : Type} (w : α × α × α × α) :
    nextRun (nextRun (nextRun w)) = w := by
  rfl

end NPFormal.OrderedPacking
