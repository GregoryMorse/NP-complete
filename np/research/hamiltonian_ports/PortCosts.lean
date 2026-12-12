import NPFormal.PermutationMatrix
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortCosts

abbrev Arc := Fin 5 × Fin 5

/-- Role labels are left guard, entry port, return port, right guard and
clause vertex. A negative slot is the same interface read from the right. -/
def back : List Arc := [(3,2),(2,1),(1,0)]
def detour : List Arc := [(0,1),(1,4),(4,2),(2,3)]
def bypass : List Arc := [(0,1),(1,2),(2,3)]
def required (optional : Bool) : List Arc :=
  if optional then back ++ detour ++ [(1,2)] else back ++ detour

def Accepts (arcs : List Arc) (optional : Bool) : Prop :=
  (∀ a, a ∈ back → a ∈ arcs) ∧ (∀ a, a ∈ detour → a ∈ arcs) ∧
    (optional=true → ∀ a, a ∈ bypass → a ∈ arcs)

theorem required_nodup (optional : Bool) : (required optional).Nodup := by
  cases optional <;> decide

theorem emitted_counts (optional : Bool) : (required optional).length=if optional then 8 else 7 := by
  cases optional <;> rfl

theorem accepts_iff (arcs : List Arc) (optional : Bool) :
    Accepts arcs optional ↔ ∀ a, a ∈ required optional → a ∈ arcs := by
  have optionalParts (a : Arc) (h : a ∈ bypass) : a ∈ detour ∨ a=(1,2) := by
    rcases (show a=(0,1) ∨ a=(1,2) ∨ a=(2,3) from by simpa [bypass] using h) with rfl|rfl|rfl
    · exact Or.inl (by decide)
    · exact Or.inr rfl
    · exact Or.inl (by decide)
  constructor
  · intro h a member
    cases optional
    · rcases List.mem_append.mp member with i|i
      · exact h.1 a i
      · exact h.2.1 a i
    · rcases List.mem_append.mp member with main|extra
      · rcases List.mem_append.mp main with i|i
        · exact h.1 a i
        · exact h.2.1 a i
      · rcases List.mem_singleton.mp extra with rfl
        exact h.2.2 rfl _ (by decide)
  · intro contains
    cases optional
    · exact ⟨fun a h => contains a (List.mem_append_left _ h),
        fun a h => contains a (List.mem_append_right _ h),fun impossible => by cases impossible⟩
    · refine ⟨fun a h => contains a (List.mem_append_left _ (List.mem_append_left _ h)),
        fun a h => contains a (List.mem_append_left _ (List.mem_append_right _ h)),fun _ a h => ?_⟩
      rcases optionalParts a h with d|both
      · exact contains a (List.mem_append_left _ (List.mem_append_right _ d))
      · exact contains a (List.mem_append_right _ (List.mem_singleton.mpr both))

theorem arc_minimum (arcs : List Arc) (optional : Bool) (works : Accepts arcs optional) :
    (if optional then 8 else 7)≤arcs.length := by
  rw [← emitted_counts]
  exact (required_nodup optional).length_le_of_subset ((accepts_iff arcs optional).mp works)

theorem attained (optional : Bool) : Accepts (required optional) optional :=
  (accepts_iff _ _).mpr (fun _ h => h)

end NPFormal.PortCosts
