import ChoiceMinimum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal
open FiniteRegions OrCubeBounds LocalTupleClauses LocalTupleGraph
namespace CliqueCost

variable {d : Nat}

def singles (a : Cube d) := card (List.finRange d) (fun i => holds a (one i))
def doubles (a : Cube d) := card (PermutationMatrix.pairs d) (fun q => holds a (two q.1 q.2))

theorem positive (a : Cube d) (zero : holds a (fun _ => false)=false) :
    ∃ i,a i=some true := by
  obtain ⟨i,_,bad⟩ := List.all_eq_false.mp zero
  refine ⟨i,?_⟩
  cases h : a i with
  | none => simp [h] at bad
  | some b => cases b <;> simp [h] at *

theorem sortedPairs (d : Nat) : (PermutationMatrix.pairs d).Nodup := by
  have eq : ((FirstTrueStar.strictPairs d).values.map Subtype.val)=PermutationMatrix.pairs d := by
    simp [FirstTrueStar.strictPairs,List.map_pmap,List.attach_map_subtype_val]
  exact eq ▸ (FirstTrueStar.strictPairs d).nodup.map Subtype.val
    (fun _ _ diff same => diff (Subtype.ext same))

/-- Charge an accepted two-true word to the coordinate other than its forced
    positive pin. If the singleton is accepted too, that coordinate must be free. -/
theorem countPairs (a : Cube d) (i : Fin d) (pos : a i=some true)
    (test : Fin d → Bool)
    (accept : ∀ j,i≠j → holds a (two i j)=true → test j=true) :
    doubles a≤card (List.finRange d) test := by
  let chosen := (PermutationMatrix.pairs d).filter (fun q => holds a (two q.1 q.2))
  let other := fun q : Fin d × Fin d => if q.1=i then q.2 else q.1
  have sides (q : Fin d × Fin d) (mem : q∈chosen) :
      q.1.val<q.2.val ∧ ((q.1=i ∧ q.2=other q) ∨ (q.1=other q ∧ q.2=i)) := by
    obtain ⟨seen,yes⟩ := List.mem_filter.mp mem
    have lt := (PermutationMatrix.mem_pairs d q.1 q.2).mp seen
    have pin := (holds_iff a _).mp yes i
    simp only [pos,two,Option.some.injEq,reduceCtorEq,false_or,eq_comm (a:=true),
      Bool.or_eq_true,beq_iff_eq] at pin
    refine ⟨lt,?_⟩
    by_cases h : q.1=i
    · exact Or.inl ⟨h,by simp [other,h]⟩
    · exact Or.inr ⟨by simp [other,h],(pin.resolve_left (Ne.symm h)).symm⟩
  have inj : (chosen.map other).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (l:=chosen) ?_ ((sortedPairs d).filter _)
    intro q r h k ne eq
    obtain ⟨left,l⟩ := sides q h
    obtain ⟨right,r'⟩ := sides r k
    rcases l with ⟨s,t⟩|⟨s,t⟩ <;> rcases r' with ⟨u,v⟩|⟨u,v⟩ <;>
      apply ne <;> apply Prod.ext <;> omega
  have bound := inj.length_le_of_subset (l₂:=(List.finRange d).filter test) (by
    intro j mem
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp mem
    have ok := (List.mem_filter.mp h).2
    obtain ⟨lt,lr⟩ := sides q h
    refine List.mem_filter.mpr ⟨List.mem_finRange _,accept _ ?_ ?_⟩
    · rcases lr with ⟨s,t⟩ | ⟨s,t⟩ <;> omega
    · rcases lr with ⟨s,t⟩ | ⟨s,t⟩
      · rw [← s,← t]; exact ok
      · rw [← t,← s,two_symm]; exact ok)
  simpa only [List.length_map,doubles,chosen,card] using bound

theorem weight (n : Nat) (size : d≤n) (a : Cube d) (zero : holds a (fun _ => false)=false) :
    pins a + ((2*n-d)*singles a + doubles a) ≤ 2*n := by
  have split := card_complement (List.finRange d) (fun i => (a i).isSome)
  rw [pinCount,List.length_finRange] at split
  by_cases hit : ∃ i,holds a (one i)=true
  · obtain ⟨i,yes⟩ := hit
    have small : singles a≤1 := singletons_le_one a zero
    have paid := Nat.mul_le_mul_left (2*n-d) small
    have bound := countPairs a i (singleton_forces a i zero yes)
      (fun j => !(a j).isSome) (by
        intro j different ok
        have h := (holds_iff a _).mp yes j
        have free := (extends_pair a i j different yes).mp ok
        simp [one,beq_eq_false_iff_ne.mpr (Ne.symm different),free] at h
        simp [h])
    omega
  · have none : singles a=0 := by
      unfold singles card
      rw [List.filter_eq_nil_iff.mpr (fun i _ h => hit ⟨i,h⟩)]
      rfl
    obtain ⟨i,h⟩ := positive a zero
    have bound := countPairs a i h (fun _ => true) (fun _ _ _ => rfl)
    unfold card at bound
    rw [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_finRange] at bound
    rw [none,Nat.mul_zero]
    omega

end CliqueCost
end SubsetChoices
