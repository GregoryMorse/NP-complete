import NPFormal.BranchSlots
import NPFormal.CliqueDual

set_option autoImplicit false
set_option warningAsError true

/-! A rank exists somewhere, but it need not have a unique writer.
For each selected input, each side has a route to some slot. Only
the reverse implication (same occupied slot implies same input and
same side) needs uniqueness. -/
namespace NPFormal.FoldedSlots

theorem obstruction {n k d h : Nat} (positive : 0 < d) (small : h < k*d)
    (event : Nat → Nat → Prop) (selected : Nat → Prop)
    (route : Nat → Fin d → Fin h → Prop)
    (writer : ∀ r, r < k → ∃ i, i < n ∧ selected i ∧ event i r)
    (mutex : ∀ i r s, i < n → event i r → event i s → r = s)
    (total : ∀ i, i < n → selected i → ∀ a, ∃ g, route i a g)
    (unique : ∀ i j a b g, i < n → j < n → selected i → selected j →
      route i a g → route j b g → i = j ∧ a = b) : False := by
  let side (q : Fin (h+1)) : Fin d := ⟨q.val % d, Nat.mod_lt _ positive⟩
  apply HallPrefix.rectangle (fun (q : Fin (h+1)) (g : Fin h) =>
    ∃ i, i < n ∧ selected i ∧ event i (q.val / d) ∧ route i (side q) g)
  · intro q
    have lt : q.val / d < k := (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
    obtain ⟨i,hi,t,w⟩ := writer _ lt
    obtain ⟨g,z⟩ := total i hi t (side q)
    exact ⟨g,i,hi,t,w,z⟩
  · rintro q p g ⟨i,hi,ti,w,u⟩ ⟨j,hj,tj,z,v⟩
    obtain ⟨eq,a⟩ := unique i j _ _ g hi hj ti tj u v
    subst j
    have same := mutex i _ _ hi w z
    have b : q.val % d = p.val % d := congrArg Fin.val a
    apply Fin.ext
    calc
      q.val = q.val % d + d * (q.val / d) := (Nat.mod_add_div _ _).symm
      _ = p.val % d + d * (p.val / d) := by rw [b, same]
      _ = p.val := Nat.mod_add_div _ _

/-- Allocate a disjoint copy of the same conditional slot on each side.
The interval [0,d*h) leaves any subsequent static slots untouched. -/
theorem copy {d h : Nat} (a : Fin d) (g : Fin h) : a.val*h + g.val < d*h := by
  have t := Nat.mul_le_mul_right h a.isLt
  rw [Nat.succ_mul] at t
  omega

theorem copy_injective {d h : Nat} (a b : Fin d) (g j : Fin h)
    (eq : a.val*h + g.val = b.val*h + j.val) : a = b ∧ g = j := by
  have before (m n : Nat) (lt : m < n) : m*h+h ≤ n*h := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right h lt
  have e : a.val = b.val := by
    by_cases l : a.val < b.val
    · have := before _ _ l
      omega
    by_cases r : b.val < a.val
    · have := before _ _ r
      omega
    omega
  rw [e] at eq
  exact ⟨Fin.ext e, Fin.ext (by omega)⟩

/-- Repeated cliques are legal. Even if the cover starts with excess
incidences, one may retain exactly d per vertex before applying this
bound (the clique property is hereditary). -/
theorem dual {V : Type} (w : V → Nat) (clique : List V → Prop)
    (vertices : List V) (groups : List (List V)) (d k cap : Nat)
    (positive : 0 < cap)
    (bound : ∀ c, clique c → (c.map w).sum ≤ cap)
    (valid : ∀ c ∈ groups, clique c)
    (cover : groups.flatten.Perm (List.replicate d vertices).flatten)
    (heavy : k * cap ≤ (vertices.map w).sum) : d*k ≤ groups.length := by
  by_cases z : d*k = 0
  · omega
  apply CliqueDual.noDeficit w clique cap (d*k) _ bound _ groups cover valid
  have copies (m : Nat) :
      ((List.replicate m vertices).flatten.map w).sum = m * (vertices.map w).sum := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append,
          List.sum_append, ih, Nat.succ_mul, Nat.add_comm]
  rw [copies]
  have lt : (d*k-1)*cap < (d*k)*cap := Nat.mul_lt_mul_of_pos_right (by omega) positive
  rw [Nat.mul_assoc] at lt
  exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left d heavy)

example : 67 * 100002 ≤ 6874997 := by decide +kernel
example : (2 * 6874997 + 100001) / 100002 = 138 := by decide +kernel
example : HallPrefix.additions 11 = 4631 := by decide +kernel
example : HallPrefix.additions 13 = 7709 := by decide +kernel

end NPFormal.FoldedSlots
