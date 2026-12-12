import NPFormal.UnitElimination
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BinaryDependencyBound

structure Gate where
  first : Nat
  second : Nat
  output : Nat
  truth : Bool → Bool → Bool

def Gate.apply (g : Gate) (word : Nat → Bool) : Nat → Bool :=
  UnitElimination.overwrite word g.output (g.truth (word g.first) (word g.second))

def Gate.parents (g : Gate) (observed : List Nat) : List Nat :=
  if g.output∈observed then g.first::g.second::observed.erase g.output else observed

theorem step_bound (g : Gate) (observed : List Nat) : (g.parents observed).length≤observed.length+1 := by
  unfold Gate.parents
  split
  · rename_i h
    rw [List.length_cons,List.length_cons,List.length_erase_of_mem h]
    have nonempty := List.length_pos_of_mem h
    omega
  · omega

theorem step_agrees (g : Gate) (observed : List Nat) (a b : Nat → Bool)
    (same : ∀ i∈g.parents observed,a i=b i) :
    ∀ i∈observed,g.apply a i=g.apply b i := by
  intro i seen
  by_cases output : g.output∈observed
  · have parents : ∀ j ∈ g.first::g.second::observed.erase g.output,a j=b j := by
      simpa only [Gate.parents,ite_eq_left output] using same
    by_cases h : i=g.output
    · subst i
      simp [Gate.apply,parents g.first (by simp),parents g.second (by simp)]
    · have kept : i∈observed.erase g.output := (List.mem_erase_of_ne h).mpr seen
      have equal := parents i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ kept))
      simp [Gate.apply,UnitElimination.overwrite,h,equal]
  · have independent : i≠g.output := fun h => output (h ▸ seen)
    have equal : a i=b i := same i (by simpa only [Gate.parents,ite_eq_right output] using seen)
    simp [Gate.apply,UnitElimination.overwrite,independent,equal]

def boundary (terminals : List Nat) : List Gate → List Nat
  | [] => terminals
  | g::gs => g.parents (boundary terminals gs)

def run (word : Nat → Bool) : List Gate → Nat → Bool
  | [] => word
  | g::gs => run (g.apply word) gs

theorem boundary_bound (terminals : List Nat) (gates : List Gate) :
    (boundary terminals gates).length≤terminals.length+gates.length := by
  induction gates with
  | nil => simp [boundary]
  | cons g gs ih =>
    have step := step_bound g (boundary terminals gs)
    change (g.parents (boundary terminals gs)).length≤_
    simp only [List.length_cons]
    omega

theorem boundary_agrees (terminals : List Nat) (gates : List Gate) (a b : Nat → Bool)
    (same : ∀ i∈boundary terminals gates,a i=b i) :
    terminals.map (run a gates)=terminals.map (run b gates) := by
  induction gates generalizing a b with
  | nil => exact List.map_congr_left same
  | cons g gs ih => exact ih _ _ (step_agrees g _ a b same)

def Essential (terminals : List Nat) (gates : List Gate) (i : Nat) : Prop :=
  ∃ a b : Nat → Bool, (∀ j,j≠i → a j=b j) ∧ terminals.map (run a gates) ≠ terminals.map (run b gates)

theorem essential_mem (terminals : List Nat) (gates : List Gate) (i : Nat)
    (used : Essential terminals gates i) : i∈boundary terminals gates := by
  obtain ⟨a,b,same,different⟩ := used
  apply Classical.byContradiction
  intro absent
  exact different (boundary_agrees terminals gates a b (fun j present => same j
    (fun eq => absent (eq ▸ present))))

theorem binary_gate_lower_bound (inputs terminals : List Nat) (gates : List Gate)
    (distinct : inputs.Nodup) (required : ∀ i∈inputs,Essential terminals gates i) :
    inputs.length-terminals.length≤gates.length := by
  have enough := distinct.length_le_of_subset (fun i hi => essential_mem terminals gates i (required i hi))
  have available := boundary_bound terminals gates
  omega

theorem disjunction_lower_bound (inputs terminals : List Nat) (gates : List Gate)
    (distinct : inputs.Nodup) (ports : terminals.length≤2)
    (semantics : ∀ w : Nat → Bool,(terminals.map (run w gates)).any id=inputs.any w) :
    inputs.length-2≤gates.length := by
  have lower := binary_gate_lower_bound inputs terminals gates distinct (by
    intro i member
    let a : Nat → Bool := fun _ => false
    let b : Nat → Bool := fun j => decide (j=i)
    refine ⟨a,b,fun j other => by simp [a,b,other],?_⟩
    intro eq
    have different := congrArg (fun (l : List Bool) => l.any id) eq
    rw [semantics,semantics] at different
    have absent : inputs.any a=false := by simp [a,List.any_eq_false]
    have found : inputs.any b=true := List.any_eq_true.mpr ⟨i,member,by simp [b]⟩
    rw [absent,found] at different
    contradiction)
  omega

end NPFormal.BinaryDependencyBound
