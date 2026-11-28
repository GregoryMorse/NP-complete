import NPFormal.PrivateBlocks
namespace NPFormal.LayoutCosts

/-- Only additive coordinates belong here. Shared boundary/reference overhead
is charged once; maxima, bit widths and other nonlinear statistics need their
own parameter maps. A concrete layout must establish this decomposition. -/
def total (n d : Nat) (shared : Fin d → Nat) (blocks : Fin n → Fin d → Nat) : Fin d → Nat :=
  fun j => shared j + PrivateBlocks.sum n (fun i => blocks i j)

def Below {d : Nat} (a b : Fin d → Nat) : Prop := ∀ j, a j ≤ b j

/-- Local dominance is preserved by an additive layout. This proves a valid
pruning rule, not that independently chosen coordinate minima are attainable. -/
theorem aggregate_lower (n d : Nat) (sharedLower sharedActual : Fin d → Nat)
    (lower actual : Fin n → Fin d → Nat)
    (hs : Below sharedLower sharedActual) (hb : ∀ i, Below (lower i) (actual i)) :
    Below (total n d sharedLower lower) (total n d sharedActual actual) := by
  intro j
  exact Nat.add_le_add (hs j) (PrivateBlocks.sum_mono n _ _ (fun i => hb i j))

theorem attained (n d : Nat) (shared : Fin d → Nat) (lower actual : Fin n → Fin d → Nat)
    (blocks : ∀ i, actual i = lower i) : total n d shared actual = total n d shared lower := by
  have same : actual = lower := funext blocks
  rw [same]

theorem constant_blocks (n d : Nat) (shared block : Fin d → Nat) (j : Fin d) :
    total n d shared (fun _ => block) j = shared j+n*block j := by
  simp only [total,PrivateBlocks.sum_constant]

/-- A sublist leaves at least one minimum-cost contribution per omitted
    occurrence. The subtraction-free form also covers empty/duplicate lists. -/
theorem sublist_slack {C : Type} (cost : C → Nat) (minimum : Nat) {small large : List C}
    (sub : small.Sublist large) (lower : ∀ c ∈ large, minimum≤cost c) :
    (small.map cost).sum+minimum*large.length≤(large.map cost).sum+minimum*small.length := by
  induction sub with
  | slnil => simp
  | cons c sub ih =>
    have first := lower c (by simp)
    have rest := ih (fun r hr => lower r (by simp [hr]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega
  | cons_cons c sub ih =>
    have rest := ih (fun r hr => lower r (by simp [hr]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

end NPFormal.LayoutCosts
