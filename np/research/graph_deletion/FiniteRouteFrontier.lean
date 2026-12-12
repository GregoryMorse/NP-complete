import Std
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.FiniteRouteFrontier

/-- Every metric measures the completed output. Metrics are shared by all
    alternatives in a comparison and may be independent of prefix sizes. -/
def weak {A : Type} (metrics : List (A → Nat)) (a b : A) : Bool :=
  metrics.all (fun metric => decide (metric a ≤ metric b))

def strict {A : Type} (metrics : List (A → Nat)) (a b : A) : Bool :=
  weak metrics a b && !weak metrics b a

def frontier {A : Type} (metrics : List (A → Nat)) (plans : List A) : List A :=
  plans.filter (fun a => !(plans.any (fun b => strict metrics b a)))

theorem weak_refl {A : Type} (metrics : List (A → Nat)) (a : A) :
    weak metrics a a = true := by
  exact List.all_eq_true.mpr (fun f _ => decide_eq_true (Nat.le_refl (f a)))

theorem weak_trans {A : Type} {metrics : List (A → Nat)} {a b c : A}
    (ab : weak metrics a b = true) (bc : weak metrics b c = true) :
    weak metrics a c = true := by
  apply List.all_eq_true.mpr
  intro f member
  exact decide_eq_true (Nat.le_trans
    (of_decide_eq_true (List.all_eq_true.mp ab f member))
    (of_decide_eq_true (List.all_eq_true.mp bc f member)))

theorem mem_frontier {A : Type} (metrics : List (A → Nat)) (plans : List A) (a : A) :
    a ∈ frontier metrics plans ↔ a ∈ plans ∧ ∀ b ∈ plans, strict metrics b a = false := by
  simp [frontier, List.any_eq_false]

def magnitude {A : Type} (metrics : List (A → Nat)) (a : A) : Nat :=
  (metrics.map (fun metric => metric a)).sum

theorem magnitude_order {A : Type} (metrics : List (A → Nat)) (a b : A)
    (ordered : weak metrics a b = true) :
    magnitude metrics a ≤ magnitude metrics b ∧
      (magnitude metrics a = magnitude metrics b → weak metrics b a = true) := by
  induction metrics with
  | nil => simp [magnitude, weak]
  | cons metric rest ih =>
    have order : metric a ≤ metric b ∧ weak rest a b = true := by
      simpa only [weak, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] using ordered
    obtain ⟨le_tail, reverse_tail⟩ := ih order.2
    have sum_a : magnitude (metric :: rest) a = metric a + magnitude rest a := rfl
    have sum_b : magnitude (metric :: rest) b = metric b + magnitude rest b := rfl
    refine ⟨by omega, fun same => ?_⟩
    have reverse_head : metric b ≤ metric a := by omega
    have reverse_rest := reverse_tail (by omega)
    simpa only [weak, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] using
      (And.intro reverse_head reverse_rest)

theorem strict_decreases {A : Type} (metrics : List (A → Nat)) (a b : A)
    (better : strict metrics a b = true) : magnitude metrics a < magnitude metrics b := by
  have pair : weak metrics a b = true ∧ weak metrics b a = false := by
    simpa [strict] using better
  obtain ⟨le, reverse⟩ := magnitude_order metrics a b pair.1
  apply Nat.lt_of_le_of_ne le
  intro same
  simp [reverse same] at pair

/-- Every discarded plan has a surviving representative no worse in
    any of the chosen metrics. Strict comparisons preserve cost ties. -/
theorem covers {A : Type} (metrics : List (A → Nat)) (plans : List A) (a : A)
    (member : a ∈ plans) :
    ∃ b ∈ frontier metrics plans, weak metrics b a = true := by
  have descent (size : Nat) : ∀ a ∈ plans, magnitude metrics a = size →
      ∃ b ∈ frontier metrics plans, weak metrics b a = true := by
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro a original size_eq
      by_cases good : a ∈ frontier metrics plans
      · exact ⟨a, good, weak_refl metrics a⟩
      · have someBetter : (plans.any (fun b => strict metrics b a)) = true := by
          cases h : plans.any (fun b => strict metrics b a) with
          | true => rfl
          | false => exact False.elim (good (by simp [frontier, original, h]))
        obtain ⟨b, present, better⟩ := List.any_eq_true.mp someBetter
        have smaller : magnitude metrics b < size := size_eq ▸ strict_decreases metrics b a better
        obtain ⟨best, kept, improves⟩ := ih _ smaller b present rfl
        have comparison : weak metrics b a = true ∧ weak metrics a b = false := by
          simpa [strict] using better
        exact ⟨best, kept, weak_trans improves comparison.1⟩
  exact descent _ a member rfl

/-- Optimize on completed outputs, allowing a suffix whose cost depends
    on more than the size vector of its input. -/
def after {A B : Type} (metrics : List (B → Nat)) (suffix : A → B) (plans : List A) : List A :=
  frontier (metrics.map (fun f => f ∘ suffix)) plans

theorem weak_after {A B : Type} (metrics : List (B → Nat)) (suffix : A → B) (a b : A) :
    weak (metrics.map (fun f => f ∘ suffix)) a b = weak metrics (suffix a) (suffix b) := by
  simp [weak, List.all_map, Function.comp_def]

theorem after_nondominated {A B : Type} (metrics : List (B → Nat)) (suffix : A → B)
    (plans : List A) (a : A) :
    a ∈ after metrics suffix plans ↔
      a ∈ plans ∧ ∀ b ∈ plans, strict metrics (suffix b) (suffix a) = false := by
  simp [after, mem_frontier, strict, weak_after]

theorem after_covers {A B : Type} (metrics : List (B → Nat)) (suffix : A → B)
    (plans : List A) (a : A) (member : a ∈ plans) :
    ∃ b ∈ after metrics suffix plans, weak metrics (suffix b) (suffix a) = true := by
  simpa only [after, weak_after] using
    (covers (metrics.map (fun f => f ∘ suffix)) plans a member)

end NPFormal.FiniteRouteFrontier
