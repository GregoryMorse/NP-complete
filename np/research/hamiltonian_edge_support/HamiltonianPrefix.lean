import NPFormal.TraversalNeighbors

/- Complete a distinct head to a permutation, retaining the given order. -/
namespace NPFormal.HamiltonianPrefix

open PermutationMatrix HamiltonianMatrix

def complete {n : Nat} (head : List (Fin n)) : List (Fin n) :=
  head ++ (List.finRange n).filter (fun i => !(head.contains i))

theorem complete_nodup {n : Nat} (head : List (Fin n)) (unique : head.Nodup) :
    (complete head).Nodup := by
  refine List.nodup_append.mpr ⟨unique, (List.nodup_finRange n).filter _, ?_⟩
  intro a before b after same
  subst b
  simp [before] at after

theorem complete_mem {n : Nat} (head : List (Fin n)) (v : Fin n) : v ∈ complete head := by
  by_cases used : v ∈ head <;> simp [complete, used]

theorem complete_length {n : Nat} (head : List (Fin n)) (unique : head.Nodup) :
    (complete head).length = n := by
  have above := (complete_nodup head unique).length_le_of_subset
    (l₂ := List.finRange n) (fun v _ => List.mem_finRange v)
  have below := (List.nodup_finRange n).length_le_of_subset (fun v _ => complete_mem head v)
  rw [List.length_finRange] at above below
  exact Nat.le_antisymm above below

def order {n : Nat} (head : List (Fin n)) (unique : head.Nodup) : Permutation n := by
  let full := complete head
  have len : full.length = n := complete_length head unique
  let read := fun i : Fin n => full[i.val]'(by rw [len]; exact i.isLt)
  refine ⟨read, ?_, ?_⟩
  · intro i j same
    have vals : i.val = j.val := ((complete_nodup head unique).getElem_inj).mp same
    exact Fin.ext vals
  · intro v
    obtain ⟨i, inside, hit⟩ := List.mem_iff_getElem.mp (complete_mem head v)
    have bound : i < n := by rw [← len]; exact inside
    exact ⟨⟨i, bound⟩, hit⟩

theorem order_prefix {n : Nat} (head : List (Fin n)) (unique : head.Nodup)
    (i : Fin n) (inside : i.val < head.length) :
    (order head unique).val i = head[i.val]'inside :=
  List.getElem_append_left inside

theorem next_index {n : Nat} (i : Fin n) (inside : i.val + 1 < n) :
    (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt inside

theorem order_consecutive {n : Nat} (head : List (Fin n)) (unique : head.Nodup)
    (k : Nat) (inside : k + 1 < head.length) :
    ∃ i : Fin n,
      (order head unique).val i = head[k]'(by omega) ∧
        (order head unique).val (next i) = head[k+1]'inside := by
  have enough : head.length ≤ n := by
    have := complete_length head unique
    unfold complete at this
    simp only [List.length_append] at this
    omega
  let i : Fin n := ⟨k, by omega⟩
  have successor : next i = ⟨k+1, by omega⟩ := Fin.ext (next_index i (by change k+1<n; omega))
  refine ⟨i, order_prefix head unique i (by exact Nat.lt_of_succ_lt inside), ?_⟩
  rw [successor]
  exact order_prefix head unique _ inside

end NPFormal.HamiltonianPrefix
