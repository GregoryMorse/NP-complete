import TerminalShapes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace TernaryColor

def shadeAt (es : Graph) (r : Row) (i : Nat) :=
  decide (0 ∈ banned (border es) i (base r))

theorem shade_free (es : Graph) (r : Row) (i : Nat) (low : degree (border es) i ≤ 1) :
    bit (shadeAt es r i) ∉ banned (border es) i (base r) := by
  let cs := banned (border es) i (base r)
  have length : cs.length ≤ 1 := by
    simpa [cs,banned,degree,List.countP_eq_length_filter] using low
  change bit (decide (0 ∈ cs)) ∉ cs
  generalize cs = ys at length ⊢
  cases ys with
  | nil => simp
  | cons a t =>
    have : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at length; omega)
    subst t
    exact (by decide : ∀ c : Color, bit (decide (0 ∈ [c])) ∉ [c]) a

theorem always_open {es : Graph} {b : Row} (h : Simple 4 es)
    (ok : Decision (slots 4) es b) (cost : es.length ≤ 8) : False := by
  obtain ⟨len,zero,exactDeg⟩ := eight_degrees h ok cost
  obtain ⟨g,sub,perm⟩ := core_as_subset h
  obtain ⟨f,correct,allowed⟩ := paint_inside g sub (perm.length_eq.trans len) (shadeAt es b)
  let w : Word := fun i => if i < 6 then base b i else f i
  apply (ok b).mp _ rfl
  apply (exists_color _ _ _).mpr
  -- Use the reference word outside the interface, even at unused indices.
  refine ⟨fun i => if i ∈ slots 4 then w i else base b i,by intro i hi; simp [hi],?_⟩
  intro e m
  have shape := h.2 _ m
  have last : e.2 ∈ slots 4 := slot_mem.mpr shape.2
  simp only [ite_eq_left last]
  have no : ¬ e.2 < 6 := by omega
  simp only [w,ite_eq_right no]
  by_cases first : e.1 < 6
  · have external : e.1 ∉ slots 4 := by rw [slot_mem]; omega
    rw [ite_eq_right external]
    have borderEdge : e ∈ border es := List.mem_filter.mpr ⟨m,by simp [inside,first]⟩
    have mem : base b e.1 ∈ banned (border es) e.2 (base b) :=
      List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨borderEdge,by simp [touch]⟩,by simp [Nat.ne_of_lt shape.1]⟩
    have dim : (banned (border es) e.2 (base b)).length = degree (border es) e.2 := by
      simp [banned,degree,List.countP_eq_length_filter]
    have positive := List.length_pos_of_mem mem
    have total := degree_parts es e.2
    have three := exactDeg e.2 last
    have same : degree g e.2 = degree (core es) e.2 := perm.countP_eq _
    have choices := allowed _ last
    simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at choices
    rcases choices with (two|full)|⟨size,eq⟩
    · have off : e.1 ≠ 2 := by
        intro a
        have atPin : 0 < degree es 2 := List.countP_pos_iff.mpr ⟨e,m,by simp [touch,a]⟩
        omega
      rw [two]
      exact (by decide : ∀ i : Fin 6, i.val ≠ 2 → ∀ x y z, base (x,y,z) i.val ≠ 2)
        ⟨_,first⟩ off b.1 b.2.1 b.2.2
    · omega
    · intro conflict
      exact shade_free es b e.2 (by omega) ((conflict.trans eq) ▸ mem)
  · have first' : e.1 ∈ slots 4 := slot_mem.mpr (by omega)
    rw [ite_eq_left first',ite_eq_right first]
    apply (legal_iff _ _).mp correct
    exact perm.mem_iff.mpr (List.mem_filter.mpr ⟨m,by simp [inside,Nat.le_of_not_gt first]⟩)

theorem nine_four {vs : List Nat} {es : Graph} {b : Row} (h : Fits vs es)
    (ok : Decision vs es b) (len : vs.length=4) : 9 ≤ es.length := by
  apply Nat.le_of_not_gt
  intro cheap
  have small := size_clean vs es b
  exact always_open (len ▸ simple_clean h b) (ok.canonical h len) (by omega)

theorem nine {vs : List Nat} {es : Graph} {b : Row} (h : Fits vs es)
    (ok : Decision vs es b) : 9 ≤ es.length := by
  generalize len : vs.length = n
  induction n using Nat.strongRecOn generalizing vs es with
  | ind n ih =>
    have lower := vertex_minimum h ok
    by_cases small : vs.length = 4
    · exact nine_four h ok small
    rcases sparse_or_dense vs es with ⟨v,m,low⟩ | full
    · have step := ih (vs.erase v).length (by rw [List.length_erase_of_mem m]; omega)
        (h.trimmed v) (ok.peel h m low) rfl
      have := trimmed es v
      omega
    · have := dense_cost h ok full
      omega

end TernaryColor
