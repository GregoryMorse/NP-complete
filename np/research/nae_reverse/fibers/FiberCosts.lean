import FiberBanks
import FiberDecision
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeFibers
open NPFormal

open TripleBridge NaeEmission NaeSizes

def construct (fixed : Bool) (f : CNF) : Input :=
  if fixed then output true f else Split.layout f

theorem measure (fixed : Bool) (f : CNF) :
    emitted (construct fixed f)=
    if bad f then (1,1) else
      (f.n+1+slots true f,f.clauses.length+(if fixed then 3 else 1)*slots true f) := by
  cases fixed
  · simpa [construct] using Split.decisionSize f
  · exact parameters true f

/-- An empty tape has a model in both the raw and pinned formats. -/
theorem deadLower (normalized : Bool) (q : Input)
    (never : ∀ w,accepts (targetKind normalized) q w≠true) : 1≤q.n ∧ 1≤q.tape.length := by
  cases h : q.tape with
  | nil =>
    exfalso
    apply never (fun _ => false)
    cases normalized <;> simp [accepts,h,targetKind,Kind.normalized,pin,satisfied,Literal.eval]
      <;> split <;> simp [Literal.eval]
  | cons a rs => exact ⟨Nat.le_trans (Nat.succ_pos a.first.index.val) a.first.index.isLt,by simp⟩

def dimensions (f : CNF) (w : List (Nat × Nat)) :=
  (f.n+1+(w.map Prod.fst).sum,(w.map Prod.snd).sum)

def Admissible (fixed : Bool) (f : CNF) (cost : Nat × Nat) :=
  if bad f then 1≤cost.1 ∧ 1≤cost.2
  else ∃ w,Bank fixed (f.clauses.map List.length) w ∧ cost=dimensions f w

theorem minCost (fixed : Bool) (f : CNF) (c : Nat × Nat) (ok : Admissible fixed f c) :
    (construct fixed f).n ≤ c.1 ∧ (construct fixed f).tape.length ≤ c.2 ∧
    3*(construct fixed f).tape.length ≤ 3*c.2 := by
  have pair : (emitted (construct fixed f)).1≤c.1 ∧ (emitted (construct fixed f)).2≤c.2 := by
    rw [measure]
    unfold Admissible at ok
    cases off : bad f <;> simp only [off,Bool.false_eq_true,ite_true,ite_false] at *
    · obtain ⟨w,bank,rfl⟩ := ok
      obtain ⟨h,t⟩ := bankMin bank
      simp only [List.map_map,List.length_map,Function.comp_def] at h t
      exact ⟨Nat.add_le_add_left h _,t⟩
    · exact ok
  exact ⟨pair.1,pair.2,Nat.mul_le_mul_left _ pair.2⟩

theorem bankOK (fixed : Bool) (ns : List Nat) : Bank fixed ns (ns.map (price fixed)) := by
  induction ns with
  | nil => exact .nil
  | cons n ns ih => exact .cons (priceOK fixed n) ih

theorem sumRows (fixed : Bool) (ns : List Nat) :
    ((ns.map (price fixed)).map Prod.snd).sum=
    ns.length+(if fixed then 3 else 1)*(ns.map (fun n => n-2)).sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_add,price]
    omega

theorem member (fixed : Bool) (f : CNF) : Admissible fixed f (emitted (construct fixed f)) := by
  rw [measure]
  unfold Admissible
  split
  · exact ⟨by decide,by decide⟩
  refine ⟨_,bankOK fixed _,?_⟩
  unfold dimensions
  rw [sumRows]
  simp [List.map_map,Function.comp_def,slots,price]

end NaeFibers
