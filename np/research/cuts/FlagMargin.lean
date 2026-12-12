import NPFormal.IntegerSums
import NPFormal.CountContracts
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.FlagMargin
open IntegerSums

def marked {n : Nat} (w : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter w

def score {n : Nat} (w : Fin n → Bool) : Int :=
  total (List.finRange n) (fun i => bit (w i))

theorem score_eq {n : Nat} (w : Fin n → Bool) : score w=(marked w).length :=
  bit_count (List.finRange n) w

def missing {n : Nat} (truth actual : Fin n → Bool) : List (Fin n) :=
  marked (fun i => truth i && !actual i)

theorem mem_missing {n : Nat} (truth actual : Fin n → Bool) (i : Fin n) :
    i ∈ missing truth actual ↔ truth i=true ∧ actual i=false := by
  simp [missing,marked,List.mem_filter]

def Valid {n : Nat} (truth actual : Fin n → Bool) : Prop :=
  (∀ i, bit (actual i)≤bit (truth i)) ∧ score truth-1≤score actual

private theorem score_partition {n : Nat} (truth actual : Fin n → Bool)
    (under : ∀ i, bit (actual i)≤bit (truth i)) :
    score truth = score actual + ((missing truth actual).length : Int) := by
  change score truth = score actual + ((marked (fun i => truth i && !actual i)).length : Int)
  rw [← score_eq (fun i => truth i && !actual i)]
  simp only [score,← total_add]
  apply total_congr
  intro i _
  have localBound := under i
  cases a : truth i <;> cases b : actual i <;> simp [a,b,bit] at localBound ⊢

private theorem at_most_one {n : Nat} {truth actual : Fin n → Bool} (h : Valid truth actual) :
    (missing truth actual).length≤1 := by
  have split := score_partition truth actual h.1
  have atLeast := h.2
  omega

def tags {n : Nat} (truth : Fin n → Bool) : List (Option (Fin n)) :=
  none :: (marked truth).map some

private theorem tags_nodup {n : Nat} (truth : Fin n → Bool) : (tags truth).Nodup := by
  have h := (List.nodup_finRange n).filter truth
  apply List.nodup_cons.mpr
  exact ⟨by simp,h.map some (fun _ _ ne eq => ne (Option.some.inj eq))⟩

theorem tag_length {n : Nat} (truth : Fin n → Bool) : (tags truth).length=(marked truth).length+1 :=
  by simp [tags]

private theorem some_tag {n : Nat} {truth : Fin n → Bool} {i : Fin n} :
    some i∈tags truth ↔ truth i=true := by simp [tags,marked]

def clear {n : Nat} (truth : Fin n → Bool) (tag : Option (Fin n)) (i : Fin n) : Bool :=
  if some i=tag then false else truth i

private theorem clear_under {n : Nat} (truth : Fin n → Bool) (tag : Option (Fin n)) (i : Fin n) :
    bit (clear truth tag i)≤bit (truth i) := by
  unfold clear
  split
  · cases truth i <;> decide
  · exact Int.le_refl _

private theorem missing_none {n : Nat} (truth : Fin n → Bool) :
    missing truth (clear truth none) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i mem
  obtain ⟨yes,no⟩ := (mem_missing _ _ _).mp mem
  simp [clear,yes] at no

private theorem missing_some {n : Nat} (truth : Fin n → Bool) (i : Fin n)
    (marked : truth i=true) : missing truth (clear truth (some i)) = [i] := by
  have fromMem (j : Fin n) : j∈missing truth (clear truth (some i)) ↔ j=i := by
    rw [mem_missing]
    by_cases same : j=i
    · subst j; simp [clear,marked]
    · simp [clear,same]
  have unique := (List.nodup_finRange n).filter (fun j => truth j && !clear truth (some i) j)
  have perm : (missing truth (clear truth (some i))).Perm [i] :=
    (List.perm_ext_iff_of_nodup unique (by simp)).mpr (by
      intro j
      change j ∈ missing truth (clear truth (some i)) ↔ j∈[i]
      rw [fromMem,List.mem_singleton])
  exact List.perm_singleton.mp perm

theorem clear_valid {n : Nat} (truth : Fin n → Bool) (tag : Option (Fin n))
    (mem : tag∈tags truth) : Valid truth (clear truth tag) := by
  refine ⟨clear_under truth tag,?_⟩
  have split := score_partition truth (clear truth tag) (clear_under truth tag)
  cases tag with
  | none => rw [missing_none] at split; simp at split; omega
  | some i => rw [missing_some truth i (some_tag.mp mem)] at split; simp at split; omega

theorem first_omission {n : Nat} {truth actual : Fin n → Bool} (h : Valid truth actual) (i : Fin n) :
    (missing truth actual).head? = some i ↔ i∈missing truth actual := by
  have len := at_most_one h
  cases ls : missing truth actual with
  | nil => simp
  | cons j rest =>
    rw [ls] at len
    have empty : rest=[] := List.length_eq_zero_iff.mp (by simpa using len)
    subst rest
    simp [eq_comm]

def omission {n : Nat} (truth actual : Fin n → Bool) : Option (Fin n) :=
  (missing truth actual).head?

theorem omission_tag {n : Nat} {truth actual : Fin n → Bool} (h : Valid truth actual) :
    omission truth actual ∈ tags truth := by
  cases found : omission truth actual with
  | none => simp [tags]
  | some i => exact some_tag.mpr ((mem_missing _ _ _).mp ((first_omission h i).mp found)).1

theorem clear_omission {n : Nat} {truth actual : Fin n → Bool} (h : Valid truth actual) :
    clear truth (omission truth actual)=actual := by
  funext i
  have under := h.1 i
  have iff := (first_omission h i).trans (mem_missing truth actual i)
  have same : some i=omission truth actual ↔ truth i=true ∧ actual i=false := by
    rw [eq_comm]
    exact iff
  rw [clear]
  cases a : truth i <;> cases b : actual i <;> simp [a,b,bit] at same under ⊢ <;> assumption

theorem omission_clear {n : Nat} (truth : Fin n → Bool) (tag : Option (Fin n)) (mem : tag∈tags truth) :
    omission truth (clear truth tag)=tag := by
  cases tag with
  | none => simp [omission,missing_none]
  | some i => simp [omission,missing_some truth i (some_tag.mp mem)]

/-- Rank zero retains all marked flags. Positive ranks omit the indicated
    marked flag in the original coordinate order. -/
def rankEquiv {n : Nat} (truth : Fin n → Bool) :
    WitnessEquiv {actual : Fin n → Bool // Valid truth actual} (Fin (tags truth).length) where
  encode actual := ⟨(tags truth).idxOf (omission truth actual.val),
    List.idxOf_lt_length_of_mem (omission_tag actual.property)⟩
  decode i := ⟨clear truth ((tags truth).get i),clear_valid _ _ (List.get_mem _ _)⟩
  decode_encode actual := Subtype.ext (by
    change clear truth ((tags truth)[(tags truth).idxOf (omission truth actual.val)]'
      (List.idxOf_lt_length_of_mem (omission_tag actual.property)))=actual.val
    rw [List.getElem_idxOf]
    exact clear_omission actual.property)
  encode_decode i := Fin.ext (by
    change (tags truth).idxOf (omission truth (clear truth ((tags truth).get i)))=i.val
    rw [omission_clear _ _ (List.get_mem _ _)]
    exact (tags_nodup truth).idxOf_getElem i.val i.isLt)

end NPFormal.FlagMargin
