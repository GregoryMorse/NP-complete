import Choices
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace DeletionChoices

/-- A bidirected pair for one directed bit. Group three undirected bits
together to avoid the price of an isolated two-way choice. -/
def exactPlan (g : Family) : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | 2 => [4]
  | 3 => if g = .directed then [4,2] else [8]
  | n+4 => 4 :: exactPlan g (n+2)

def triangle (g : Family) (a : Nat) : Bool := g != .directed && a%2 == 0

def plan (g : Family) (a : Nat) (strict : Bool) : List Nat :=
  if strict then
    if triangle g a then 3 :: exactPlan g a else exactPlan g (a+1)
  else exactPlan g a

def factor (g : Family) (a : Nat) (strict : Bool) : Nat :=
  if strict then if triangle g a then 3 else 2 else 1

theorem pair_step (g : Family) (e : Bool) (n : Nat) :
    due g e 4 + minimum g e (n+2) false = minimum g e (n+4) false := by
  cases g <;> cases e <;> simp [due, penalty, minimum, price] <;> omega

theorem exact_sharp (g : Family) (e : Bool) (a : Nat) :
    (exactPlan g a).prod = 2^a ∧
    ((exactPlan g a).map (due g e)).sum = minimum g e a false ∧
    ∀ x ∈ exactPlan g a, x = 2 ∨ x = 4 ∨ x = 8 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    match a with
    | 0 | 1 | 2 | 3 => cases g <;> cases e <;> decide
    | n+4 =>
      obtain ⟨prod,cost,valid⟩ := ih (n+2) (by omega)
      rw [exactPlan,List.prod_cons,prod,List.map_cons,List.sum_cons,cost,pair_step]
      refine ⟨?_,rfl,?_⟩
      · rw [show n+4=n+2+2 by omega,Nat.pow_add 2 (n+2) 2,Nat.mul_comm 4]
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | rest
        · simp
        · exact valid x rest

theorem sharp (g : Family) (e : Bool) (a : Nat) (strict : Bool) :
    (plan g a strict).prod = 2^a * factor g a strict ∧
    ((plan g a strict).map (due g e)).sum = minimum g e a strict ∧
    ∀ x ∈ plan g a strict, x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 8 := by
  obtain ⟨prod,cost,valid⟩ := exact_sharp g e a
  obtain ⟨more,plus,other⟩ := exact_sharp g e (a+1)
  cases strict with
  | false =>
    simp only [plan, factor, Bool.false_eq_true, ite_false, Nat.mul_one,prod,cost,true_and]
    intro x h
    specialize valid x h
    omega
  | true =>
    simp only [plan,factor,ite_true]
    by_cases tri : triangle g a = true
    · simp only [tri,ite_true,List.prod_cons,prod,List.map_cons,List.sum_cons,cost]
      refine ⟨Nat.mul_comm ..,?_,?_⟩
      · cases g <;> cases e <;> simp [triangle,due,penalty,minimum,price] at tri ⊢ <;>
          (repeat' split) <;> omega
      · intro x h
        rcases List.mem_cons.mp h with rfl | rest
        · simp
        · specialize valid x rest
          omega
    · simp only [tri,Bool.false_eq_true,ite_false,more,plus,Nat.pow_succ 2 a,true_and]
      constructor
      · cases g <;> cases e <;> simp [triangle,minimum,price] at tri ⊢ <;>
          (repeat' split) <;> omega
      · intro x h
        specialize other x h
        omega

theorem optimal (g : Family) (e : Bool) (rs : List Nat) (h : ∀ r ∈ rs, 2 ≤ r)
    (a d : Nat) (pos : 0 < d) (count : rs.prod = 2^a*d) :
    ((plan g a (decide (d>1))).map (due g e)).sum ≤ (rs.map (due g e)).sum := by
  rw [(sharp g e a _).2.1]
  exact lower g e rs h a d pos count

end DeletionChoices
