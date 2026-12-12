import WalkOneHotCost
import NPFormal.TypedCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OneHotPrefixCosts
open VariableOneHot WalkOneHotCost

def extra (d : Nat) : Nat := d-3
def lost (d : Nat) : Nat := pairCount (d-3)

def thin (d : Nat) : Cost :=
  let base := raw d
  ⟨extra d,base.clauses+extra d,base.occurrences+2*extra d,min 3 d⟩

theorem pair_gap (d : Nat) (large : 3≤d) : pairCount d=3*d-6+lost d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  clear large
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3+(k+1)=3+k+1 by omega,pair_succ]
    have old : (3+k)-3=k := by omega
    change pairCount (3+k)+(3+k)=3*(3+k+1)-6+pairCount (3+k+1-3)
    rw [show 3+k+1-3=k+1 by omega,pair_succ,ih]
    unfold lost
    rw [old]
    omega

theorem row_gap (d : Nat) :
    (thin d).helpers=(compact d).helpers ∧
    (thin d).clauses=(compact d).clauses+lost d ∧
    (thin d).occurrences=(compact d).occurrences+2*lost d ∧
    (thin d).width=(compact d).width := by
  by_cases small : d≤3
  · have zero : d-3=0 := by omega
    simp [thin,extra,lost,zero,pairCount,compact,raw,blockCost,OneHotPrograms.clauses,
      OneHotPrograms.occurrences,small,Nat.min_eq_right small]
  · have h := pair_gap d (by omega)
    change d*(d-1)/2=3*d-6+lost d at h
    change d-3=d-3 ∧ (1+d*(d-1)/2)+(d-3)=OneHotPrograms.clauses d+lost d ∧
      (d+2*(d*(d-1)/2))+2*(d-3)=OneHotPrograms.occurrences d+2*lost d ∧ min 3 d=min 3 d
    rw [OneHotPrograms.clauses,OneHotPrograms.occurrences,ite_eq_right small,ite_eq_right small,h]
    omega

theorem lost_positive (d : Nat) : 0<lost d ↔ 5≤d := by
  by_cases enough : 5≤d
  · have step := pair_succ (d-4)
    change 0<pairCount (d-3) ↔ _
    rw [show d-3=(d-4)+1 by omega,step]
    omega
  · have small : d-3=0 ∨ d-3=1 := by omega
    rcases small with small | small <;> simp [lost,small,pairCount,enough]

def totals (cost : Nat → Cost) (lengths : List Nat) : Cost :=
  (lengths.map cost).foldr Cost.add ⟨0,0,0,0⟩

theorem tape_gap (lengths : List Nat) :
    let c := totals compact lengths
    let t := totals thin lengths
    let gap := (lengths.map lost).sum
    t.helpers=c.helpers ∧ t.clauses=c.clauses+gap ∧
      t.occurrences=c.occurrences+2*gap ∧ t.width=c.width := by
  induction lengths with
  | nil => decide
  | cons d rest ih =>
    obtain ⟨h,m,l,k⟩ := row_gap d
    obtain ⟨hr,mr,lr,kr⟩ := ih
    simp only [totals,List.map_cons,List.foldr_cons,List.sum_cons,Cost.add] at hr mr lr kr ⊢
    rw [h,m,l,k,hr,mr,lr,kr]
    omega

theorem thin_sizes (lengths : List Nat) :
    let h := (lengths.map extra).sum
    let t := totals thin lengths
    let r := totals raw lengths
    t.helpers=h ∧ t.clauses=r.clauses+h ∧ t.occurrences=r.occurrences+2*h := by
  induction lengths with
  | nil => decide
  | cons d rest ih =>
    obtain ⟨a,b,c⟩ := ih
    simp only [totals,List.map_cons,List.foldr_cons,List.sum_cons,Cost.add,thin] at a b c ⊢
    omega

end NPFormal.OneHotPrefixCosts
