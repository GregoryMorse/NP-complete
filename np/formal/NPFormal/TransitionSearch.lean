import NPFormal.PlanningSeparator

set_option autoImplicit false
set_option warningAsError true

/-! Witness reconstruction for transition systems. There is no assumption
that greedy search will find a word, or that a CNF uses a particular
numbering of the state bits. -/

namespace NPFormal.TransitionSearch

variable {S I : Type}

/-- Set-valued layers need only include all forced successors. -/
def Covers (f : S → S) (a b : S → Prop) : Prop :=
  ∀ s, a s → b (f s)

theorem preimage (f : S → S) (b : S → Prop) :
    Covers f (fun s => b (f s)) b :=
  fun _ h => h

def run (s : S) : List (S → S) → S
  | [] => s
  | f :: fs => run (f s) fs

/-- Pull a terminal target back through one selected action per layer. -/
def pull (b : S → Prop) : List (S → S) → S → Prop
  | [] => b
  | f :: fs => fun s => pull b fs (f s)

theorem pull_iff (b : S → Prop) (s : S) (fs : List (S → S)) :
    pull b fs s ↔ b (run s fs) := by
  induction fs generalizing s with
  | nil => exact Iff.rfl
  | cons f fs ih => exact ih (f s)

theorem reset (first : S → S) (fs : List (S → S)) (goal : S)
    (fits : ∀ s, pull (fun x => x = goal) fs (first s)) :
    ∀ s, run s (first :: fs) = goal :=
  fun s => (pull_iff (fun x => x = goal) (first s) fs).mp (fits s)

/-- An inverse index map and the same sign at the source restore each bit. -/
def transport (src : I → I) (neg a : I → Bool) : I → Bool :=
  fun i => Bool.xor (a (src i)) (neg i)

theorem undo (src dst : I → I) (neg a : I → Bool)
    (inv : ∀ i, src (dst i) = i) :
    transport dst (fun i => neg (dst i)) (transport src neg a) = a := by
  funext i
  simp only [transport, inv]
  cases a i <;> cases neg (dst i) <;> rfl

theorem append_run (a : S) (left right : List (S → S)) :
    run a (left ++ right) = run (run a left) right := by
  induction left generalizing a with
  | nil => rfl
  | cons f fs ih => exact ih (f a)

/-- A streamed middle word joins a prefix with the preimage of a goal.
The same rule applies at a fully fixed intermediate state. -/
theorem bridge (a b : S) (left middle right : List (S → S))
    (joinAt : pull (fun x => x = b) right (run (run a left) middle)) :
    run a (left ++ middle ++ right) = b := by
  rw [append_run, append_run]
  exact (pull_iff (fun x => x = b) _ _).mp joinAt

/-- An untrusted search may choose different distinguishing wires for
every forward state. Each obstruction only needs to exclude that one
state from the entire suffix set. -/
theorem incompatible (past future : S → Prop) (wire : S → I → Bool)
    (keep : S → I → Prop)
    (apart : ∀ a, past a → ∀ b, future b →
      ∃ i, keep a i ∧ wire a i ≠ wire b i) :
    ¬ ∃ s, past s ∧ future s := by
  rintro ⟨s, ha, hb⟩
  obtain ⟨_, _, h⟩ := apart s ha s hb
  exact h rfl

/-- Resolving every action against a covering row discharges the
assumptions common to all the case proofs. No mutex is needed. -/
theorem discharge (parent : Prop) (action : I → Prop)
    (cover : ∃ i, action i) (children : ∀ i, parent → ¬ action i) :
    ¬ parent := by
  obtain ⟨i, h⟩ := cover
  exact fun hp => children i hp h

end NPFormal.TransitionSearch
