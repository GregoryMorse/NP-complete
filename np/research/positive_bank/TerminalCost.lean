import TerminalPlan
import Lean.Data.Json

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace PositiveBank.Orientation
open NPFormal.TripleBridge
open Lean

def dims (p : Input) (r : Nat) (tag : Bool) : Nat × Nat :=
  (p.n + 5*p.tape.length + r + helpers r + tag.toNat, 4*p.tape.length + guards r)

/-- Within this four-row library, the two size coordinates induce
exactly the same ordering as the number of mixed source labels. -/
theorem order (p : Input) (i j : Nat) (tag : Bool) :
    ((dims p i tag).1 ≤ (dims p j tag).1 ↔ i ≤ j) ∧
    ((dims p i tag).2 ≤ (dims p j tag).2 ↔ i ≤ j) := by
  unfold dims helpers guards
  dsimp only
  split <;> split <;> omega

theorem floor_cost (p : Input) (one tag : Bool) :
    (∃ us, Layout one p.tape us ∧ dims p (mixed ⟨p.n,us⟩).length tag = dims p 0 tag) ↔
      ∃ x, accepts (if one then .exactOne else .nae) p x = true := by
  rw [← floor]
  constructor
  · rintro ⟨us,h,eq⟩
    have le := (order p (mixed ⟨p.n,us⟩).length 0 tag).1.mp (Nat.le_of_eq (congrArg Prod.fst eq))
    have no := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
    exact ⟨us,h,by rw [no]; exact fun _ e => e⟩
  · rintro ⟨us,h,sub⟩
    have nd : (mixed ⟨p.n,us⟩).Nodup := (List.nodup_finRange _).filter _
    have zero := Nat.eq_zero_of_le_zero (nd.length_le_of_subset sub)
    exact ⟨us,h,by rw [zero]⟩

def data (m : Mask) : List Bool := [m.1,m.2.1,m.2.2]
def privateData (a : Aux) : List Bool := [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2]

def masks : List Mask :=
  [false,true].flatMap fun i => [false,true].flatMap fun j =>
    [false,true].map fun k => (i,j,k)

def probe : IO Unit := do
  for m in masks do
    if allowed false m then
      for v in masks do
        let u := rotate m v
        let a := fill (high m) u.1 u.2.1 u.2.2
        let inputs := rotate m (invert m v)
        IO.println (Json.arr #[toJson (data m),toJson (data v),toJson (high m),
          toJson (data inputs), toJson (privateData a),toJson (block (high m) inputs a)]).compress

end PositiveBank.Orientation
