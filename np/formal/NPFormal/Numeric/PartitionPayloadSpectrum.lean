import NPFormal.Numeric.SubsetCoefficients
import NPFormal.Numeric.SmallOnes
import NPFormal.Numeric.SpernerFour
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PartitionPayload
open PartitionCore SubsetCoefficients

def grouped (ones twos threes : Nat) : List Nat :=
  List.replicate ones 1 ++ (List.replicate twos 2 ++ List.replicate threes 3)

theorem group_small (items : List Nat) (fit : ∀ a ∈ items, 0 < a ∧ a < 4) :
    ∃ ones twos threes, items.Perm (grouped ones twos threes) := by
  induction items with
  | nil => exact ⟨0, 0, 0, .nil⟩
  | cons a rest ih =>
    obtain ⟨ones, twos, threes, shape⟩ := ih (fun v mem => fit v (List.mem_cons_of_mem _ mem))
    have head := fit a (List.mem_cons_self)
    have cases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases cases with rfl | rfl | rfl
    · exact ⟨ones+1, twos, threes, shape.cons 1⟩
    · refine ⟨ones, twos+1, threes, ?_⟩
      unfold grouped at shape ⊢
      simp only [List.replicate_succ, List.cons_append]
      exact List.perm_cons_append_cons 2 shape
    · refine ⟨ones, twos, threes+1, ?_⟩
      unfold grouped at shape ⊢
      rw [← List.append_assoc, List.replicate_succ]
      apply List.perm_cons_append_cons
      simpa only [List.append_assoc] using shape

theorem grouped_length (a b c : Nat) : (grouped a b c).length = a+b+c := by
  simp [grouped, Nat.add_assoc]

private theorem sixTable : ∀ a b : Fin 7, a.val+b.val≤6 →
    let count := rawCount (grouped a.val b.val (6-a.val-b.val))/2
    count≤10 ∧ (count<8 ∨ count%4≠0) := by decide

private theorem sevenTable : ∀ a b : Fin 8, a.val+b.val≤7 →
    rawCount (grouped a.val b.val (7-a.val-b.val))/2<16 := by decide

private theorem grouped_bound {n : Nat} (items : Fin n → Nat)
    (fit : ∀ i, 0 < items i ∧ items i < 4) :
    ∃ a b, a+b≤n ∧ rawCount ((List.finRange n).map items) =
      rawCount (grouped a b (n-a-b)) := by
  obtain ⟨a,b,c,h⟩ := group_small ((List.finRange n).map items) (by
    intro value mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact fit i)
  have length := h.length_eq
  rw [List.length_map, List.length_finRange, grouped_length] at length
  have rest : n-a-b=c := by omega
  exact ⟨a,b,by omega,by rw [rest]; exact rawCount_perm h⟩

theorem six_spectrum_bound (items : Fin 6 → Nat) (fit : ∀ i, 0 < items i ∧ items i < 4) :
    let count := CountCubes.count (truth items)
    count≤10 ∧ (count<8 ∨ count%4≠0) := by
  obtain ⟨a,b,length,same⟩ := grouped_bound items fit
  rw [normalized_count_eq, same]
  exact sixTable ⟨a,by omega⟩ ⟨b,by omega⟩ length

theorem seven_bound (items : Fin 7 → Nat) (fit : ∀ i, 0 < items i ∧ items i < 4) :
    CountCubes.count (truth items)<16 := by
  obtain ⟨a,b,length,same⟩ := grouped_bound items fit
  rw [normalized_count_eq, same]
  exact sevenTable ⟨a,by omega⟩ ⟨b,by omega⟩ length

def unitNormalized (n : Nat) : Nat :=
  if n % 2 = 0 then SmallOnes.binomial (n-1) (n/2) else 0

def unitRaw (n : Nat) : Nat := if n=0 then 1 else 2*unitNormalized n

theorem unit_mass (n : Nat) : mass (fun _ : Fin n => 1) = n := by
  simp [mass, List.map_const']

theorem unit_normalized_eq (n : Nat) :
    CountCubes.count (truth (fun _ : Fin n => 1)) = unitNormalized n := by
  cases n with
  | zero => exact (empty_counts _).2
  | succ n =>
    unfold unitNormalized
    split
    · rename_i even
      have massEven : mass (fun _ : Fin (n+1) => 1)%2=0 := by rw [unit_mass];exact even
      rw [← tail_count _ massEven]
      unfold tailTruth
      rw [unit_mass, SmallOnes.count_binomial]
      rfl
    · rename_i notEven
      have odd : mass (fun _ : Fin (n+1) => 1)%2=1 := by rw [unit_mass];omega
      exact (BooleanBranches.count_zero_iff _).mpr (odd_rejects _ odd)

theorem unit_raw_eq (n : Nat) : CountCubes.count (raw (fun _ : Fin n => 1)) = unitRaw n := by
  cases n with
  | zero => exact (empty_counts _).1
  | succ n =>
    rw [raw_count, unit_normalized_eq]
    simp [unitRaw, Nat.mul_comm]

theorem small_unit_normalized (n : Fin 14) (enough : 6≤n.val) :
    unitNormalized n.val<8 ∨ unitNormalized n.val%4≠0 := by
  exact (show ∀ k : Fin 14, 6≤k.val →
    unitNormalized k.val<8 ∨ unitNormalized k.val%4≠0 from by decide) n enough

theorem small_unit_strict (n : Fin 16) (enough : 6≤n.val) :
    unitNormalized n.val<16 ∨ unitNormalized n.val%8≠0 := by
  exact (show ∀ k : Fin 16, 6≤k.val →
    unitNormalized k.val<16 ∨ unitNormalized k.val%8≠0 from by decide) n enough

theorem small_unit_raw (n : Fin 10) (enough : 5≤n.val) : unitRaw n.val≠8 := by
  exact (show ∀ k : Fin 10, 5≤k.val → unitRaw k.val≠8 from by decide) n enough

end NPFormal.PartitionPayload
