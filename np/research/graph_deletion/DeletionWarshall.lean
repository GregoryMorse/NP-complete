import DeletionBidirectedView
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionWarshall
open DeletionBidirectedView (Walk Acyclic)

abbrev Matrix (n : Nat) (A : Type) := Fin n → Fin n → A

def step {n : Nat} (old : Matrix n Bool) (k : Fin n) : Matrix n Bool :=
  fun i j => old i j || (old i k && old k j)

def run {n : Nat} (old : Matrix n Bool) : List (Fin n) → Matrix n Bool
  | [] => old
  | k::ks => run (step old k) ks

def ClosedAt {n : Nat} (r : Matrix n Bool) (k : Fin n) : Prop :=
  ∀ i j,r i k=true → r k j=true → r i j=true

theorem step_iff {n : Nat} (old : Matrix n Bool) (k i j : Fin n) :
    step old k i j=true ↔ old i j=true ∨ (old i k=true ∧ old k j=true) := by
  simp only [step,Bool.or_eq_true_iff,Bool.and_eq_true]

theorem step_keeps {n : Nat} (old : Matrix n Bool) (k i j : Fin n) (arc : old i j=true) :
    step old k i j=true := (step_iff old k i j).mpr (Or.inl arc)

theorem closes_pivot {n : Nat} (old : Matrix n Bool) (k : Fin n) : ClosedAt (step old k) k := by
  intro i j first last
  have left : old i k=true := ((step_iff old k i k).mp first).elim id And.left
  have right : old k j=true := ((step_iff old k k j).mp last).elim id And.right
  exact (step_iff old k i j).mpr (Or.inr ⟨left,right⟩)

theorem preserves_closure {n : Nat} (old : Matrix n Bool) (k p : Fin n) (closed : ClosedAt old p) :
    ClosedAt (step old k) p := by
  intro i j first last
  apply (step_iff old k i j).mpr
  rcases (step_iff old k i p).mp first with left | ⟨toK,fromK⟩
  · rcases (step_iff old k p j).mp last with right | ⟨inK,outK⟩
    · exact Or.inl (closed i j left right)
    · exact Or.inr ⟨closed i k left inK,outK⟩
  · rcases (step_iff old k p j).mp last with right | ⟨_,outK⟩
    · exact Or.inr ⟨toK,closed k j fromK right⟩
    · exact Or.inr ⟨toK,outK⟩

theorem run_keeps {n : Nat} (old : Matrix n Bool) (ps : List (Fin n)) (i j : Fin n) (arc : old i j=true) :
    run old ps i j=true := by
  induction ps generalizing old with
  | nil => exact arc
  | cons k ks ih => exact ih (step old k) (step_keeps old k i j arc)

theorem run_preserves {n : Nat} (old : Matrix n Bool) (ps : List (Fin n)) (k : Fin n)
    (closed : ClosedAt old k) : ClosedAt (run old ps) k := by
  induction ps generalizing old with
  | nil => exact closed
  | cons p rest ih => exact ih (step old p) (preserves_closure old p k closed)

theorem run_closes {n : Nat} (old : Matrix n Bool) (ps : List (Fin n)) (k : Fin n) (member : k∈ps) :
    ClosedAt (run old ps) k := by
  induction ps generalizing old with
  | nil => simp at member
  | cons p rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact run_preserves _ rest k (closes_pivot old k)
    · exact ih (step old p) later

abbrev NonemptyWalk {n : Nat} (base : Matrix n Bool) := Walk (fun i j => base i j=true) (fun _ => false)

theorem run_sound {n : Nat} (base old : Matrix n Bool) (ps : List (Fin n))
    (previous : ∀ i j,old i j=true → NonemptyWalk base i j) :
    ∀ i j,run old ps i j=true → NonemptyWalk base i j := by
  induction ps generalizing old with
  | nil => exact previous
  | cons p rest ih =>
    apply ih (step old p)
    intro i j found
    rcases (step_iff old p i j).mp found with immediate | ⟨left,right⟩
    · exact previous i j immediate
    · exact Walk.append (previous i p left) (previous p j right)

theorem run_complete {n : Nat} (base : Matrix n Bool) (i j : Fin n) (path : NonemptyWalk base i j) :
    run base (List.finRange n) i j=true := by
  induction path with
  | step arc _ _ => exact run_keeps _ _ _ _ arc
  | @append left mid right _ _ a b => exact run_closes base _ mid (List.mem_finRange mid) left right a b

theorem reachable {n : Nat} (base : Matrix n Bool) (i j : Fin n) :
    run base (List.finRange n) i j=true ↔ NonemptyWalk base i j :=
  ⟨run_sound base base _ (fun _ _ arc => Walk.step arc rfl rfl) i j,run_complete base i j⟩

theorem diagonal {n : Nat} (base : Matrix n Bool) :
    (∀ i, run base (List.finRange n) i i=false) ↔ Acyclic (fun i j => base i j=true) (fun _ => false) := by
  constructor
  · intro clear i path
    exact Bool.false_ne_true ((clear i) ▸ (reachable base i i).mpr path)
  · intro acyclic i
    cases bit : run base (List.finRange n) i i
    · rfl
    · exact False.elim (acyclic i ((reachable base i i).mp bit))

end NPFormal.DeletionWarshall
