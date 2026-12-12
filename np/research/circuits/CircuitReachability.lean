import BooleanCircuitModel
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CircuitReachability
open BooleanCircuitModel

def close (first : Nat) : List Gate → List Nat → List Nat
  | [], roots => roots
  | g::gs, roots =>
    let tail := close (first+1) gs roots
    if first ∈ tail then g.arguments ++ tail else tail

def Closed (first : Nat) : List Gate → List Nat → Prop
  | [], _ => True
  | g::gs, marked => (first∈marked → ∀ i∈g.arguments,i∈marked) ∧ Closed (first+1) gs marked

theorem roots_included (first : Nat) (gs : List Gate) (roots : List Nat) :
    roots ⊆ close first gs roots := by
  induction gs generalizing first with
  | nil => exact fun _ h => h
  | cons g gs ih =>
    intro i known
    simp only [close]
    split
    · exact List.mem_append_right _ (ih _ known)
    · exact ih _ known

theorem closed_extend_below (first : Nat) (gs : List Gate) (marked extra : List Nat)
    (closed : Closed first gs marked) (below : ∀ i∈extra,i<first) :
    Closed first gs (extra++marked) := by
  induction gs generalizing first with
  | nil => trivial
  | cons g gs ih =>
    change (first∈marked → ∀ i∈g.arguments,i∈marked) ∧ Closed (first+1) gs marked at closed
    constructor
    · intro seen i arg
      rcases List.mem_append.mp seen with h|h
      · exact (Nat.lt_irrefl _ (below _ h)).elim
      · exact List.mem_append_right _ (closed.1 h i arg)
    · exact ih _ closed.2 (fun i found => Nat.lt_succ_of_lt (below i found))

theorem closed (first : Nat) (gs : List Gate) (roots : List Nat) (ordered : wellFormed first gs = true) :
    Closed first gs (close first gs roots) := by
  induction gs generalizing first with
  | nil => trivial
  | cons g gs ih =>
    have parts := Bool.and_eq_true_iff.mp ordered
    have tail := ih (first+1) parts.2
    simp only [close]
    split
    · constructor
      · exact fun _ i arg => List.mem_append_left _ arg
      · exact closed_extend_below _ _ _ _ tail
          (fun i arg => Nat.lt_succ_of_lt ((scoped_iff g first).mp parts.1 i arg))
    · rename_i unused
      exact ⟨fun h => (unused h).elim,tail⟩

theorem least (first : Nat) (gs : List Gate) (roots marked : List Nat)
    (included : roots ⊆ marked) (candidate : Closed first gs marked) :
    close first gs roots ⊆ marked := by
  induction gs generalizing first with
  | nil => exact included
  | cons g gs ih =>
    have h : (first∈marked → ∀ i∈g.arguments,i∈marked) ∧ Closed (first+1) gs marked := candidate
    have tail := ih (first+1) h.2
    simp only [close]
    split
    · rename_i used
      intro i known
      rcases List.mem_append.mp known with arg|known
      · exact h.1 (tail used) i arg
      · exact tail known
    · exact tail

def indices (first length : Nat) (marked : List Nat) : List Nat :=
  (List.range' first length).filter (fun i => decide (i∈marked))

theorem indices_minimum (first : Nat) (gs : List Gate) (roots marked : List Nat)
    (included : roots ⊆ marked) (candidate : Closed first gs marked) :
    (indices first gs.length (close first gs roots)).length ≤ (indices first gs.length marked).length := by
  have distinct : (indices first gs.length (close first gs roots)).Nodup :=
    (List.nodup_range' (s := first) (n := gs.length)).filter (fun i => decide (i∈close first gs roots))
  apply distinct.length_le_of_subset
  intro i known
  have h := List.mem_filter.mp known
  exact List.mem_filter.mpr ⟨h.1,decide_eq_true (least first gs roots marked included candidate
    (of_decide_eq_true h.2))⟩

def needsConstant : Gate → Bool
  | .constant _ | .conj [] | .disj [] => true
  | _ => false

def reserve (first : Nat) (marked : List Nat) : List Gate → Bool
  | [] => false
  | g::gs => (decide (first∈marked) && needsConstant g) || reserve (first+1) marked gs

theorem later_reserved (first : Nat) (marked : List Nat) (g : Gate) (gs : List Gate)
    (h : reserve (first+1) marked gs=true) : reserve first marked (g::gs)=true := by
  simp [reserve,h]

theorem marked_constant_reserved (first : Nat) (marked : List Nat) (g : Gate) (gs : List Gate)
    (live : first∈marked) (constant : needsConstant g=true) : reserve first marked (g::gs)=true := by
  simp [reserve,live,constant]

end NPFormal.CircuitReachability
