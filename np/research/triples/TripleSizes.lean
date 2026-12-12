import TripleBridge
import NPFormal.ClauseCosts

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TripleSizes
open TripleBridge

def pinCount (n : Nat) (mode : Bool) : Nat := if 0 < n && mode then 1 else 0

def emitted (f : CNF) : Nat × Nat × Nat × Nat :=
  (f.n, f.clauses.length, (f.clauses.map List.length).sum, ClauseCosts.width f.clauses)

private theorem pin_shape (n : Nat) (mode : Bool) :
    let rows := pin n mode
    rows.length = pinCount n mode ∧ (rows.map List.length).sum = pinCount n mode ∧
      ClauseCosts.width rows = pinCount n mode := by
  cases mode <;> by_cases h : 0 < n <;> simp [pin, pinCount, h, ClauseCosts.width]

private theorem row_shape {n : Nat} (exact : Bool) (t : Triple n) :
    (localRows exact t).length = (if exact then 4 else 2) ∧
    ((localRows exact t).map List.length).sum = (if exact then 9 else 6) ∧
    ClauseCosts.width (localRows exact t) = 3 := by
  cases exact <;> exact ⟨rfl,rfl,rfl⟩

private theorem tape_shape {n : Nat} (exact : Bool) (ts : List (Triple n)) :
    let rows := ts.flatMap (localRows exact)
    rows.length = (if exact then 4 else 2) * ts.length ∧
    (rows.map List.length).sum = (if exact then 9 else 6) * ts.length ∧
    ClauseCosts.width rows = (if ts.isEmpty then 0 else 3) := by
  induction ts with
  | nil => simp [ClauseCosts.width]
  | cons t ts ih =>
      have h := row_shape exact t
      simp only [List.flatMap_cons, List.length_append, List.map_append, List.sum_append,
        ClauseCosts.width_append, h.1, h.2.1, h.2.2, ih.1, ih.2.1, ih.2.2,
        List.length_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false, Nat.mul_add,
        Nat.mul_one, Nat.add_comm]
      split <;> decide

theorem live_parameters (kind : Kind) (p : Input) :
    let e := pinCount p.n kind.normalized
    let m := p.tape.length
    emitted (live kind p) =
      (p.n, (if kind.exact then 4 else 2) * m + e,
        (if kind.exact then 9 else 6) * m + e, if m = 0 then e else 3) := by
  have core := tape_shape kind.exact p.tape
  have extra := pin_shape p.n kind.normalized
  unfold emitted live
  simp only [List.length_append, List.map_append, List.sum_append, ClauseCosts.width_append,
    core.1, core.2.1, core.2.2, extra.1, extra.2.1, extra.2.2]
  have small : pinCount p.n kind.normalized ≤ 1 := by unfold pinCount; split <;> decide
  cases p.tape with
  | nil => simp
  | cons t ts =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.length_cons, Nat.succ_ne_zero]
      have order : pinCount p.n kind.normalized ≤ 3 := Nat.le_trans small (by decide)
      have h : Nat.max 3 (pinCount p.n kind.normalized) = 3 := by exact Nat.max_eq_left order
      rw [h]

theorem parameters (kind : Kind) (p : Input) :
    let e := pinCount p.n kind.normalized
    let m := p.tape.length
    emitted (compile kind p) =
      if zeroGuard kind p then (0,1,0,0)
      else (p.n, (if kind.exact then 4 else 2) * m + e,
        (if kind.exact then 9 else 6) * m + e, if m = 0 then e else 3) := by
  cases h : zeroGuard kind p
  · simpa [compile, h] using live_parameters kind p
  · rw [show compile kind p = falseCNF by simp [compile, h]]
    rfl

theorem false_clause_minimum (f : CNF) (unsat : ∀ w, ¬f.Satisfied w) : 1 ≤ f.clauses.length := by
  cases h : f.clauses with
  | nil =>
      have empty := (PalomarBridge.satisfied_iff_all f (fun _ => false)).mpr (by simp [h])
      exact (unsat _ empty).elim
  | cons c cs => simp

end NPFormal.TripleSizes
