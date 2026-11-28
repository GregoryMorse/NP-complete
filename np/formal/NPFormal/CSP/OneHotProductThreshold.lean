import NPFormal.CSP.VariableOneHot
import Init.Data.Nat.Sqrt.Lemmas
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OneHotProductThreshold

def Improves (d r c : Nat) : Prop :=
  let sequential := VariableOneHot.blockCost (fun _ => true) d
  let row := VariableOneHot.blockCost (fun _ => true) r
  let col := VariableOneHot.blockCost (fun _ => true) c
  let padding := r*c-d
  r+c+row.helpers+col.helpers<sequential.helpers ∧
    row.clauses+col.clauses+3*d+padding<sequential.clauses ∧
    row.occurrences+col.occurrences+7*d+2*padding<sequential.occurrences

private theorem improves_of_gaps {d r c : Nat} (input : 3<d) (row : 3<r) (col : 3<c)
    (occurrences : 2*(r*c-d)+9*(r+c)-18<2*d) : Improves d r c := by
  simp only [Improves,VariableOneHot.blockCost,Bool.true_eq,ite_true,OneHotPrograms.clauses,
    OneHotPrograms.occurrences,ite_eq_right (Nat.not_le.mpr input),
    ite_eq_right (Nat.not_le.mpr row),ite_eq_right (Nat.not_le.mpr col)]
  omega

private theorem above_ninety_nine {d : Nat} (wide : 100≤d) :
    ∃ r c, 0<c ∧ d≤r*c ∧ Improves d r c := by
  let a := Nat.sqrt d
  have low : a*a≤d := Nat.sqrt_le d
  have high : d<(a+1)*(a+1) := Nat.lt_succ_sqrt d
  have ten : 10≤a := by
    by_cases h : 10≤a
    · exact h
    have ha : a+1≤10 := by omega
    have bound := Nat.mul_le_mul ha ha
    omega
  have upper : d≤a*(a+2) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at high ⊢
    omega
  have first : a*(a+1)=a*a+a := by rw [Nat.mul_succ]
  have second : a*(a+2)=a*(a+1)+a := by rw [Nat.mul_succ a (a+1)]
  let b := if d≤a*a then a else if d≤a*(a+1) then a+1 else a+2
  have shape : a≤b ∧ b≤a+2 ∧ d≤a*b ∧ a*b-d<a := by
    unfold b
    split
    · omega
    · split <;> omega
  have linear : 10*a≤d := Nat.le_trans (Nat.mul_le_mul_right a ten) low
  exact ⟨a,b,by omega,shape.2.2.1,improves_of_gaps (by omega) (by omega) (by omega) (by omega)⟩

/-- Terminal-three axes yield a shape with fewer helpers, clauses and
    literal occurrences at every frequency from 75 onwards. -/
theorem exists_improvement {d : Nat} (wide : 75≤d) : ∃ r c, 0<c ∧ d≤r*c ∧ Improves d r c := by
  by_cases larger : 100≤d
  · exact above_ninety_nine larger
  by_cases a : d≤77
  · exact ⟨7,11,by decide,by omega,improves_of_gaps (by omega) (by decide) (by decide) (by omega)⟩
  by_cases b : d≤80
  · exact ⟨8,10,by decide,by omega,improves_of_gaps (by omega) (by decide) (by decide) (by omega)⟩
  by_cases c : d≤81
  · exact ⟨9,9,by decide,by omega,improves_of_gaps (by omega) (by decide) (by decide) (by omega)⟩
  by_cases e : d≤84
  · exact ⟨7,12,by decide,by omega,improves_of_gaps (by omega) (by decide) (by decide) (by omega)⟩
  by_cases f : d≤90
  · exact ⟨9,10,by decide,by omega,improves_of_gaps (by omega) (by decide) (by decide) (by omega)⟩
  exact ⟨9,11,by decide,by omega,improves_of_gaps (by omega) (by decide) (by decide) (by omega)⟩

end NPFormal.OneHotProductThreshold
