import PackFiveShapes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TernaryColor.Packed

namespace Five
variable {es g : Graph}

def digits (es : Graph) (i : Nat) : Fin 6 :=
  if h : i < (ports es).length then ⟨(ports es)[i].1 % 6, Nat.mod_lt _ (by decide)⟩ else 0

def ownersOf (es : Graph) := (ports es).map Prod.snd

theorem hits (h : Simple 5 es) (r : Row) (w : Word) (i : Nat) (atI : i < (ports es).length) :
    permittedAt (ownersOf es) (digits es) r w i = true ↔
      base r (ports es)[i].1 ≠ w (ports es)[i].2 := by
  have bound := ((port_mem h _).mp (List.getElem_mem atI)).2
  simp [permittedAt,ownersOf,List.getElem?_map,List.getElem?_eq_getElem atI,digits,atI,
    Nat.mod_eq_of_lt bound]

theorem port_check (h : Simple 5 es) (small : (ports es).length ≤ 5) (r : Row) (w : Word) :
    fitsAt (ownersOf es) (digits es) r w = true ↔
      ∀ e ∈ es, e.1 < 6 → base r e.1 ≠ w e.2 := by
  rw [fitsAt,List.all_eq_true]
  constructor
  · intro test e m low
    obtain ⟨i,atI,same⟩ := List.mem_iff_getElem.mp ((port_mem h e).mpr ⟨m,low⟩)
    have valid := (hits h r w i atI).mp (test i (List.mem_range.mpr (by omega)))
    rwa [same] at valid
  · intro tested i _
    by_cases atI : i < (ports es).length
    · obtain ⟨m,low⟩ := (port_mem h _).mp (List.getElem_mem atI)
      exact (hits h r w i atI).mpr (tested _ m low)
    · simp [permittedAt,ownersOf,List.getElem?_map,List.getElem?_eq_none (Nat.le_of_not_gt atI)]

theorem counts (h : Simple 5 es) (small : (ports es).length ≤ 5)
    (perm : g.Perm (core es)) (r : Row) :
    count (slots 5) es r = fibers (ownersOf es) (digits es) g r := by
  unfold fibers inventory
  rw [List.countP_filter]
  apply count_transfer
  intro f w fixed on
  rw [legal_iff,Bool.and_eq_true,port_check h small,legal_iff]
  constructor
  · intro proper
    constructor
    · intro e m lt
      have off : e.1 ∉ slots 5 := by rw [slot_mem]; omega
      have ne := proper e m
      rwa [fixed _ off,on _ (slot_mem.mpr (h.2 _ m).2)] at ne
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
    · rw [fixed _ (by rw [slot_mem]; omega)]
      exact border _ m small
    rw [on _ (slot_mem.mpr (by omega))]
    apply internal
    exact perm.mem_iff.mpr (List.mem_filter.mpr ⟨m,by simp [inside,Nat.le_of_not_gt small]⟩)

/-- The check covers all eligible five-vertex graphs. It proves more
    than unequal counts: two positive rows lie on opposite sides of 3. -/
theorem uneven {b : Row} (h : Simple 5 es) (canon : Canonical b) (dense : Dense (slots 5) es)
    (small : es.length ≤ 10) (decision : Decision (slots 5) es b) :
    (∃ r, r≠b ∧ count (slots 5) es r < 3) ∧ (∃ r, r≠b ∧ 2 < count (slots 5) es r) := by
  obtain ⟨g,sub,perm⟩ := pick_core h
  obtain ⟨length,x,which,eq⟩ := profile h decision dense small
  have legal := checked sub
  have layout : ownersOf es = positions g x := owners h perm x eq
  have size := port_length h
  have small' : (ports es).length ≤ 5 := by rcases which with q|q <;> omega
  have len : (ownersOf es).length = (ports es).length := List.length_map _
  have ok : good (ownersOf es) g = true := by
    have same := perm.length_eq
    rcases which with ⟨rfl,a⟩|⟨m,a⟩
    · have gs : g.length = 5 := same.trans a
      have need : (ownersOf es).length = 5 := by omega
      simpa [check,gs,caseOk,←layout,need] using legal
    · have gs : g.length = 6 := same.trans a
      have need : (ownersOf es).length = 4 := by omega
      have all : (slots 5).all (fun v => caseOk g v 4) = true := by simpa [check,gs] using legal
      have instance' := List.all_eq_true.mp all x m
      simpa [caseOk,←layout,need] using instance'
  have match' : noMatch (ownersOf es) g b = true := by
    rcases canon with rfl|rfl
    · exact (Bool.and_eq_true_iff.mp ok).1
    · exact (Bool.and_eq_true_iff.mp ok).2
  have tab := counts h small' perm
  simp only [tab]
  apply exclude _ _ _ _ match'
  · rw [←tab]
    exact Nat.eq_zero_of_not_pos (fun p => (decision b).mp p rfl)
  · intro r diff
    rw [←tab]
    exact (decision r).mpr diff

theorem proved : CheckFive := by
  intro graph b d simple canon dense small u
  obtain ⟨⟨r,dr,low⟩,⟨s,ds,high⟩⟩ := uneven simple canon dense small u.decision
  rw [u.2,ite_eq_right dr] at low
  rw [u.2,ite_eq_right ds] at high
  omega

end Five

theorem complete : Lower := finite_cutoff proved Five.proved

theorem uniform_edges {vs : List Nat} {es : Graph} {b : Row} {d : Nat} (h : Fits vs es)
    (u : Uniform vs es b d) : exactEdges.length ≤ es.length :=
  ((complete _ _ _ h u.decision).2.2 d u).1

theorem strict_optimum :
    (Fits fiveNodes exactEdges ∧ Uniform fiveNodes exactEdges (flipLast reject) 3) ∧
    ∀ vs es bad d, Fits vs es → Uniform vs es bad d → 1 < d →
      fiveNodes.length ≤ vs.length ∧ exactEdges.length ≤ es.length := by
  refine ⟨⟨fits_three.2.2,strict_solution⟩,?_⟩
  intro vs es bad d h u strict
  have lower := (complete _ _ _ h u.decision).2.2 d u
  exact ⟨lower.2 strict,lower.1⟩

theorem exact_optimum :
    (Fits fourNodes exactEdges ∧ Uniform fourNodes exactEdges (flipLast reject) 1) ∧
    ∀ vs es bad, Fits vs es → Uniform vs es bad 1 →
      fourNodes.length ≤ vs.length ∧ exactEdges.length ≤ es.length :=
  ⟨exact_vertex_optimum.1,fun _ _ _ h u => ⟨vertex_minimum h u.decision,uniform_edges h u⟩⟩

end TernaryColor.Packed
