import PackGraph
import PackFourChecks
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TernaryColor.Packed

variable {es g : Graph} {b : Row} {d : Pick}

theorem count_transfer (vs : List Nat) (r : Row) (p q : Word → Bool)
    (test : ∀ f w, (∀ i, i ∉ vs → f i = base r i) → (∀ i ∈ vs, f i = w i) →
      (p f = true ↔ q w = true)) :
    (extend vs (base r)).countP p = (extend vs (base reject)).countP q := by
  induction vs generalizing p q with
  | nil =>
    simp [extend,test (base r) (base reject) (by simp) (by simp)]
  | cons i xs ih =>
    have step (c : Color) : (extend xs (base r)).countP (given i p c) =
        (extend xs (base reject)).countP (given i q c) := by
      apply ih
      intro f w fixed on
      apply test
      · intro j hj
        have ne : j≠i ∧ j∉xs := by simpa using hj
        simp [put,ne.1,fixed j ne.2]
      · intro j hj
        by_cases eq : j=i
        · simp [eq,put]
        simp [put,eq,on _ ((List.mem_cons.mp hj).resolve_left eq)]
    rw [step_count,step_count,step,step,step]

theorem accept_iff (fit : Matches es d) (r : Row) (w : Word) :
    accept d r w = true ↔ ∀ v ∈ slots 4, ∀ u ∈ links es v, base r u ≠ w v := by
  change _ ↔ ∀ v ∈ [6,7,8,9], ∀ u ∈ links es v, base r u ≠ w v
  simp only [accept,agrees,Bool.and_eq_true,fit _ (show 0<4 by decide),fit _ (show 1<4 by decide),
    fit _ (show 2<4 by decide),fit _ (show 3<4 by decide),Nat.reduceAdd,List.all_eq_true,
    bne_iff_ne,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,and_assoc]

theorem counts (h : Simple 4 es) (fit : Matches es d) (perm : g.Perm (core es)) (r : Row) :
    count (slots 4) es r = total d g r := by
  unfold total inventory
  rw [List.countP_filter]
  apply count_transfer
  intro f w fixed on
  rw [legal_iff,Bool.and_eq_true,accept_iff fit,legal_iff]
  constructor
  · intro proper
    constructor
    · intro v m u l
      obtain ⟨lt,e⟩ := mem_links.mp l
      have ne : f u ≠ f v := proper _ e
      rwa [fixed _ (outside u lt),on v m] at ne
    · intro e m
      obtain ⟨edge,inside'⟩ := List.mem_filter.mp (perm.mem_iff.mp m)
      have lo : 6 ≤ e.1 := of_decide_eq_true inside'
      have shape := h.2 _ edge
      rw [← on _ (slot_mem.mpr (by omega)),← on _ (slot_mem.mpr (by omega))]
      exact proper e edge
  · rintro ⟨border,internal⟩ e m
    have shape := h.2 _ m
    have right := slot_mem.mpr shape.2
    rw [on _ right]
    by_cases small : e.1 < 6
    · rw [fixed _ (outside _ small)]
      exact border _ right _ (mem_links.mpr ⟨small,m⟩)
    rw [on _ (slot_mem.mpr (by omega))]
    apply internal
    exact perm.mem_iff.mpr (List.mem_filter.mpr ⟨m,by simp [inside,Nat.le_of_not_gt small]⟩)

theorem proved : CheckFour := by
  intro graph bad simple phase sat
  obtain ⟨data,fit⟩ := choose_contacts simple sat
  obtain ⟨shape,sub,perm⟩ := core_as_subset simple
  have two := at_least_two simple sat
  have table := verified shape sub (perm.length_eq.symm ▸ two)
  have ok' : ok shape bad = true := by
    rcases phase with rfl|rfl
    · exact (Bool.and_eq_true_iff.mp table).1
    · exact (Bool.and_eq_true_iff.mp table).2
  have same := counts simple fit perm
  have zero : total data shape bad = 0 := by
    rw [← same]
    exact Nat.eq_zero_of_not_pos (fun p => (sat bad).mp p rfl)
  obtain ⟨cannot,price⟩ := consequence data shape bad ok' zero
  constructor
  · apply Classical.byContradiction
    intro no
    apply cannot
    intro r diff
    have yes := (sat r).mpr diff
    have less : count (slots 4) graph r ≠ 1 := fun e => no ⟨r,e⟩
    rw [←same]
    omega
  · intro uniform
    have exactCount (r : Row) (diff : r≠bad) : total data shape r = 1 := by
      rw [←same,uniform.2,ite_eq_right diff]
    rw [← link_cost simple fit,← perm.length_eq]
    exact price exactCount

theorem strict_vertex_minimum {vs : List Nat} (h : Fits vs es) (sat : Decision vs es b)
    (many : ∀ r, r≠b → 1 < count vs es r) : 5 ≤ vs.length := by
  have dim := vertex_minimum h sat
  by_cases small : vs.length=4
  · obtain ⟨r,one⟩ := (liftFour proved _ _ _ h small sat).1
    have := many r ((sat r).mp (by omega))
    omega
  omega

theorem four_exact {vs : List Nat} (h : Fits vs es) (u : Uniform vs es b 1)
    (n : vs.length = 4) : 11 ≤ es.length :=
  (liftFour proved _ _ _ h n u.decision).2 u

end TernaryColor.Packed
