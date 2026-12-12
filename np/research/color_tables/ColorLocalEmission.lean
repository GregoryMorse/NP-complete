import ColorLocalMinimum

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ColorLocalEmission
open ColorTableBridge ColorLocalMinimum FiniteDomainTables

private theorem emitted_rows (left right : List Nat) (hl : left.Nodup) (hr : right.Nodup)
    {t : Test} (found : t ∈ optimal left right) :
    t.tape.Nodup ∧ ∀ row ∈ t.tape, ∃ x ∈ left, ∃ y ∈ right, row = t.scope.key x y := by
  cases on : active left right
  · simp [optimal, on] at found
  · obtain ⟨x, hx, hy⟩ := (active_iff _ _).mp on
    cases left with
    | nil => simp at hx
    | cons l ls =>
      cases right with
      | nil => simp at hy
      | cons r rs =>
        cases ls with
        | nil =>
          cases rs with
          | nil =>
            simp [optimal, on] at found
            subst t
            simp
          | cons b bs =>
            simp [optimal, on] at found
            subst t
            have unique : ((r :: b :: bs).filter (· != l)).Nodup := hr.filter _
            refine ⟨unique.map _ (fun a z ne same => ne (by simpa using same)), ?_⟩
            intro row member
            obtain ⟨a, h, rfl⟩ := List.mem_map.mp member
            exact ⟨l, by simp, a, (List.mem_filter.mp h).1, rfl⟩
        | cons b bs =>
          cases rs with
          | nil =>
            simp [optimal, on] at found
            subst t
            have unique : ((l :: b :: bs).filter (· != r)).Nodup := hl.filter _
            refine ⟨unique.map _ (fun a z ne same => ne (by simpa using same)), ?_⟩
            intro row member
            obtain ⟨a, h, rfl⟩ := List.mem_map.mp member
            exact ⟨a, (List.mem_filter.mp h).1, r, by simp, rfl⟩
          | cons c cs =>
            simp [optimal, on] at found
            subst t
            exact ⟨rows_nodup hl hr, fun _ member => rows_iff.mp member |>.imp (fun _ h =>
              h.imp_right (fun ⟨y, hy, _, eq⟩ => ⟨y, hy, eq⟩))⟩

def emit (p : Lists) (e : Fin p.graph.n × Fin p.graph.n) (t : Test) : Table p.graph.n :=
  ⟨t.scope.columns e.1 e.2, t.tape⟩

private theorem projected (p : Lists) (e : Fin p.graph.n × Fin p.graph.n) (t : Test)
    (w : Fin p.graph.n → Nat) :
    (emit p e t).scope.map w = t.scope.key (w e.1) (w e.2) := by
  cases h : t.scope <;> simp [emit, h, Scope.columns, Scope.key]

def edgeTerms (p : Lists) (e : Fin p.graph.n × Fin p.graph.n) : List Test :=
  optimal (p.domains e.1) (p.domains e.2)

def packed (p : Lists) : Instance :=
  ⟨p.graph.n, p.domains, p.unique, p.graph.edges.flatMap (fun e => (edgeTerms p e).map (emit p e))⟩

theorem semantics (p : Lists) (w : Fin p.graph.n → Nat) :
    accepts p w ↔ InDomains (packed p) w ∧ InTables (packed p) w := by
  constructor
  · rintro ⟨domain, edges⟩
    refine ⟨domain, ?_⟩
    intro table found
    obtain ⟨e, inGraph, inTables⟩ := List.mem_flatMap.mp found
    obtain ⟨t, inEdge, rfl⟩ := List.mem_map.mp inTables
    change (emit p e t).scope.map w ∈ t.tape
    rw [projected]
    exact ((optimal_exact _ _ _ (domain e.1) _ (domain e.2)).mpr (edges e inGraph)) t inEdge
  · rintro ⟨domain, tables⟩
    refine ⟨domain, ?_⟩
    intro e inGraph
    apply (optimal_exact _ _ _ (domain e.1) _ (domain e.2)).mp
    intro t inEdge
    have present : emit p e t ∈ (packed p).tables :=
      List.mem_flatMap.mpr ⟨e, inGraph, List.mem_map.mpr ⟨t, inEdge, rfl⟩⟩
    have h := tables _ present
    change (emit p e t).scope.map w ∈ t.tape at h
    rw [projected] at h
    exact h

private theorem legal_key (p : Lists) (e : Fin p.graph.n × Fin p.graph.n) (t : Test)
    {x y : Nat} (hx : x ∈ p.domains e.1) (hy : y ∈ p.domains e.2) :
    TableLabels.Legal (packed p) (emit p e t) (t.scope.key x y) := by
  have different : ∀ s : Scope, (s.key x y).length = (s.columns e.1 e.2).length := by
    intro s
    cases s <;> rfl
  refine ⟨different t.scope, ?_⟩
  rcases t with ⟨s, tape⟩
  cases s
  · intro j
    exact Fin.elim0 j
  · intro j
    have atZero : j = ⟨0, (by decide : 0 < 1)⟩ := @Subsingleton.elim (Fin 1) _ _ _
    subst j
    exact hx
  · intro j
    have atZero : j = ⟨0, (by decide : 0 < 1)⟩ := @Subsingleton.elim (Fin 1) _ _ _
    subst j
    exact hy
  · intro j
    have bound : j.val < 2 := j.isLt
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with z | o
    · have eq : j = ⟨0, (by decide : 0 < 2)⟩ := Fin.ext z
      subst j
      exact hx
    · have eq : j = ⟨1, (by decide : 1 < 2)⟩ := Fin.ext o
      subst j
      exact hy

theorem wellTyped (p : Lists) : TableLabels.WellTyped (packed p) := by
  intro table found row inTable
  obtain ⟨e, _, inTables⟩ := List.mem_flatMap.mp found
  obtain ⟨t, inEdge, rfl⟩ := List.mem_map.mp inTables
  obtain ⟨x, hx, y, hy, rfl⟩ := (emitted_rows _ _ (p.unique e.1) (p.unique e.2) inEdge).2 _ inTable
  exact legal_key p e t hx hy

theorem normalized (p : Lists) : HiddenTableLayout.Normalized (packed p) := by
  intro table found
  obtain ⟨e, inGraph, inTables⟩ := List.mem_flatMap.mp found
  obtain ⟨t, inEdge, rfl⟩ := List.mem_map.mp inTables
  have different : e.1 ≠ e.2 := by
    intro same
    have order := p.graph.forward e inGraph
    rw [same] at order
    omega
  have ns : (t.scope.columns e.1 e.2).Nodup := by
    cases t.scope
    · exact List.nodup_nil
    · simp [Scope.columns]
    · simp [Scope.columns]
    · exact List.nodup_cons.mpr ⟨fun h => different (List.mem_singleton.mp h), by simp⟩
  refine ⟨ns, (emitted_rows _ _ (p.unique e.1) (p.unique e.2) inEdge).1, ?_⟩
  exact fun row hr => (wellTyped p _ found row hr).shape

theorem binary (p : Lists) : TableEndpoints.Binary (packed p) := by
  intro table found
  obtain ⟨e, _, inTables⟩ := List.mem_flatMap.mp found
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp inTables
  cases h : t.scope
  · rw [show (emit p e t).scope = [] by simp [emit, Scope.columns, h]]
    exact Nat.zero_le 2
  · rw [show (emit p e t).scope = [e.1] by simp [emit, Scope.columns, h]]
    exact (by decide : 1 ≤ 2)
  · rw [show (emit p e t).scope = [e.2] by simp [emit, Scope.columns, h]]
    exact (by decide : 1 ≤ 2)
  · rw [show (emit p e t).scope = [e.1,e.2] by simp [emit, Scope.columns, h]]
    exact Nat.le_refl 2

def target (p : Lists) : CSPCNF.binaryProblem.Instance :=
  ⟨⟨⟨packed p, normalized p⟩, binary p⟩, wellTyped p⟩

def reduction : ParsimoniousReduction listsProblem CSPCNF.binaryProblem where
  map := target
  witnesses p := (WitnessEquiv.refl (Fin p.graph.n → Nat)).restrict _ _ (semantics p)

def preReduction : ParsimoniousReduction precoloredProblem CSPCNF.binaryProblem :=
  preToLists.trans reduction

end NPFormal.ColorLocalEmission
