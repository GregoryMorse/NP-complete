import CoverMinimum
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover
open ClauseFrontier FiniteRegions MaxSatBridge
variable {n : Nat}

theorem satisfied (p : CNF) (a : Fin p.n → Bool) :
    accepts (supports p) (encode a) ↔ ∀ r∈rows p,hit a r=true := by
  apply (interpreted (supports p) (encode a)).symm.trans
  apply (on_source p a).symm.trans
  exact (agree p a).trans (all_hits (output p) a)

theorem clause_failure (p : CNF) (point : Row p.n → Fin p.n → Bool)
    (crit : Critical (rows p) point) (r : Row p.n) (hr : r∈rows p) :
    Failure (supports p) r (encode (point r)) := by
  obtain ⟨miss,rest,fixes⟩ := crit r hr
  refine ⟨Nat.le_of_eq (count_encode _),?_,?_,?_⟩
  · rintro ⟨l,hl,on⟩
    rw [read_encode,off _ miss hl] at on
    contradiction
  · intro s hs ne
    rcases List.mem_append.mp ((reduce_spec (raw p)).1 hs) with old | guard
    · simpa only [meets,read_encode,hit,List.any_eq_true] using rest s old ne
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp guard
    cases h : point r i <;> simp [meets,pair,read_encode,Literal.eval,h]
  · intro l hl
    refine ⟨encode (ClauseFrontier.flip (point r) l.index),(satisfied p _).mpr (fixes l hl),?_⟩
    intro a on
    rw [read_encode] at on ⊢
    by_cases same : a.index=l.index
    · right
      have chosen := (sign a _).mp on
      rw [ClauseFrontier.flip,ite_eq_left same] at chosen
      apply unique_sign (point r) same
      rw [off _ miss hl]
      apply Bool.eq_false_iff.mpr
      intro yes
      have eq := (sign a _).mp yes
      rw [← eq] at chosen
      cases h : point r a.index <;> simp [h] at chosen
    · left
      simpa only [ClauseFrontier.flip,Literal.eval,ite_eq_right same] using on

def hole (a : Fin n → Bool) (i : Fin n) : Fin (n+n) → Bool :=
  Fin.addCases (fun j => decide (j≠i) && !(a j)) (fun j => decide (j≠i) && a j)

theorem missing (a : Fin n → Bool) (i : Fin n) (l : Literal n) :
    read (hole a i) l=true ↔ l.index≠i ∧ l.eval a=true := by
  rcases l with ⟨j,b⟩
  cases b <;> simp only [hole,read,label,Literal.eval,Bool.false_eq_true,ite_true,ite_false,
    Fin.addCases_left,Fin.addCases_right,Bool.and_eq_true_iff,decide_eq_true_eq]

theorem hole_small (a : Fin n → Bool) (i : Fin n) : chosen (hole a i) ≤ n := by
  rw [chosen_split]
  have bound : ∀ j ∈ List.finRange n,localSum (hole a i) j ≤ 1 := by
    intro j _
    unfold localSum indicator
    simp only [missing]
    cases h : a j <;> by_cases q : j=i <;> simp [Literal.eval,q,h]
  simpa using mass_le_const _ _ 1 bound

theorem pair_member (i : Fin n) (l : Literal n) : l∈pair i ↔ l.index=i := by
  rcases l with ⟨j,b⟩
  cases b <;> simp [pair]

/-- A pair requirement is essential if both values can be used while
holding the other variables fixed, and the partial selection meets all
other requirements. -/
theorem pair_failure (p : CNF) (a : Fin p.n → Bool) (i : Fin p.n)
    (other : ∀ s∈supports p,s≠pair i → meets (hole a i) s) :
    Failure (supports p) (pair i) (hole a i) := by
  refine ⟨hole_small _ _,?_,other,?_⟩
  · rintro ⟨l,mem,on⟩
    exact ((missing _ _ _).mp on).1 ((pair_member _ _).mp mem)
  · intro l hl
    let b := fun j => if j=i then l.positive else a j
    have old (t : Literal p.n) (ht : t.index≠i) : t.eval b=t.eval a := by
      simp only [Literal.eval,b,ite_eq_right ht]
    have idx := (pair_member _ _).mp hl
    refine ⟨encode b,(on_word _ _).mpr ?_,?_⟩
    · intro s hs
      apply List.any_eq_true.mpr
      by_cases eq : s=pair i
      · subst s
        exact ⟨l,hl,(sign l b).mpr (by simp [b,idx])⟩
      obtain ⟨t,ht,yes⟩ := other s hs eq
      obtain ⟨ne,v⟩ := (missing _ _ _).mp yes
      exact ⟨t,ht,(old t ne).trans v⟩
    · intro t yes
      rw [read_encode] at yes
      by_cases same : t.index=i
      · right
        apply unique_sign b (same.trans idx.symm)
        exact yes.trans ((sign l b).mpr (by simp [b,idx])).symm
      · exact Or.inl ((missing _ _ _).mpr ⟨same,(old t same).symm.trans yes⟩)

/-- One common polarity per surviving variable suffices. Unit clauses
may force bits, since the antichain has already removed their pairs. -/
theorem unate (p : CNF) (base : Fin p.n → Bool)
    (all : ∀ r∈rows p,∀ l∈r,l.eval base=true) (r : Row p.n) (hr : r∈supports p) :
    ∃ w, Failure (supports p) r w := by
  rcases List.mem_append.mp ((reduce_spec (raw p)).1 hr) with old | guard
  · exact ⟨_,clause_failure p _ (unate_critical p base all) r old⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp guard
  refine ⟨_,pair_failure p base i ?_⟩
  intro s hs ne
  have someOutside : ∃ t∈s,t.index≠i := by
    apply Classical.byContradiction
    intro no
    apply ne
    apply minimal (reduce_spec (raw p)).2.2 hs hr
    intro l hl
    exact (pair_member _ _).mpr (Classical.byContradiction (fun h => no ⟨l,hl,h⟩))
  obtain ⟨t,ht,away⟩ := someOutside
  rcases List.mem_append.mp ((reduce_spec (raw p)).1 hs) with old | guard
  · exact ⟨t,ht,(missing _ _ _).mpr ⟨away,all s old t ht⟩⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp guard
  rw [(pair_member _ _).mp ht] at away
  exact ⟨⟨j,base j⟩,(pair_member _ _).mpr rfl,(missing _ _ _).mpr
    ⟨away,(sign _ _).mpr rfl⟩⟩

end NPFormal.PairedCover
