import FiniteRouteFrontier
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DominatingRouteMenu
open FiniteRouteFrontier

/-- Weak comparisons can extend either end of a strict comparison. -/
theorem strict_extend {Y : Type} (metrics : List (Y → Nat)) {a b c d : Y}
    (ab : weak metrics a b=true) (bc : strict metrics b c=true) (cd : weak metrics c d=true) :
    strict metrics a d=true := by
  have pair : weak metrics b c=true ∧ weak metrics c b=false := by
    simpa [strict] using bc
  have forward := weak_trans (weak_trans ab pair.1) cd
  cases back : weak metrics d a with
  | false => simp [strict,forward,back]
  | true =>
    have reverse := weak_trans (weak_trans cd back) ab
    rw [reverse] at pair
    exact False.elim (Bool.noConfusion pair.2)

theorem cost_eq {Y : Type} (metrics : List (Y → Nat)) {a b : Y}
    (ab : weak metrics a b=true) (ba : weak metrics b a=true) :
    metrics.map (fun f => f a)=metrics.map (fun f => f b) := by
  apply List.map_congr_left
  intro f inMetrics
  exact Nat.le_antisymm (of_decide_eq_true (List.all_eq_true.mp ab f inMetrics))
    (of_decide_eq_true (List.all_eq_true.mp ba f inMetrics))

/-- The smaller menu covers every original choice in the same metrics. A
    retained choice is efficient in one menu exactly when it is efficient in both. -/
theorem reduced_iff {R Y : Type} (metrics : List (Y → Nat)) (emit : R → Y)
    (whole smaller : List R) (subset : ∀ a ∈ smaller,a∈whole)
    (replacement : ∀ a ∈ whole,∃ b ∈ smaller,weak metrics (emit b) (emit a)=true) (r : R) :
    r ∈ after metrics emit smaller ↔ r∈smaller ∧ r∈after metrics emit whole := by
  rw [after_nondominated,after_nondominated]
  constructor
  · intro h
    refine ⟨h.1,subset r h.1,fun a ha => ?_⟩
    obtain ⟨b,hb,order⟩ := replacement a ha
    cases better : strict metrics (emit a) (emit r) with
    | false => rfl
    | true =>
      have conflict := strict_extend metrics order better (weak_refl metrics (emit r))
      rw [h.2 b hb] at conflict
      exact False.elim (Bool.noConfusion conflict)
  · rintro ⟨hr,_,h⟩
    exact ⟨hr,fun a ha => h a (subset a ha)⟩

theorem reduced_covers {R Y : Type} (metrics : List (Y → Nat)) (emit : R → Y)
    (whole smaller : List R)
    (replacement : ∀ a ∈ whole,∃ b ∈ smaller,weak metrics (emit b) (emit a)=true)
    (r : R) (hr : r∈whole) :
    ∃ b ∈ after metrics emit smaller,weak metrics (emit b) (emit r)=true := by
  obtain ⟨a,ha,improves⟩ := replacement r hr
  obtain ⟨b,hb,better⟩ := after_covers metrics emit smaller a ha
  exact ⟨b,hb,weak_trans better improves⟩

/-- Dropping covered alternatives preserves the complete set of efficient cost
    vectors, even when tied solutions are represented by different codecs. -/
theorem same_frontier_costs {R Y : Type} (metrics : List (Y → Nat)) (emit : R → Y)
    (whole smaller : List R) (subset : ∀ a ∈ smaller,a∈whole)
    (replacement : ∀ a ∈ whole,∃ b ∈ smaller,weak metrics (emit b) (emit a)=true) (v : List Nat) :
    (∃ a ∈ after metrics emit whole,metrics.map (fun f => f (emit a))=v) ↔
      (∃ b ∈ after metrics emit smaller,metrics.map (fun f => f (emit b))=v) := by
  constructor
  · rintro ⟨a,ha,hv⟩
    have spec := (after_nondominated metrics emit whole a).mp ha
    obtain ⟨b,hb,better⟩ := reduced_covers metrics emit whole smaller replacement a spec.1
    have bb := (after_nondominated metrics emit smaller b).mp hb
    have noBetter := spec.2 b (subset b bb.1)
    have reverse : weak metrics (emit a) (emit b)=true := by
      cases h : weak metrics (emit a) (emit b) with
      | true => rfl
      | false => simp [strict,better,h] at noBetter
    exact ⟨b,hb,(cost_eq metrics better reverse).trans hv⟩
  · rintro ⟨b,hb,hv⟩
    exact ⟨b,((reduced_iff metrics emit whole smaller subset replacement b).mp hb).2,hv⟩

end NPFormal.DominatingRouteMenu
