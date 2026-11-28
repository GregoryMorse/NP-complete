import NPFormal.DirectedSplit
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.TwoPortObstruction
open PermutationMatrix HamiltonianMatrix TraversalNeighbors

def coordinates (n : Nat) : WitnessEquiv (Fin n × Fin 2) (Fin (n*2)) :=
  WitnessEquiv.finProduct n 2 (by decide)

def crossing {n : Nat} (source : Fin n → Fin n → Bool) (x y : Fin n × Fin 2) : Bool :=
  x.2.val == 1 && y.2.val == 0 && x.1 != y.1 && source x.1 y.1

def portAdjacent {n : Nat} (linked : Bool) (source : Fin n → Fin n → Bool)
    (x y : Fin n × Fin 2) : Bool :=
  (decide (x.1=y.1 ∧ x.2≠y.2) && linked) || crossing source x y || crossing source y x

def adjacent {n : Nat} (linked : Bool) (source : Fin n → Fin n → Bool)
    (x y : Fin (n*2)) : Bool := portAdjacent linked source ((coordinates n).decode x) ((coordinates n).decode y)

theorem symmetric {n : Nat} (linked : Bool) (source : Fin n → Fin n → Bool)
    (x y : Fin (n*2)) : adjacent linked source x y=adjacent linked source y x := by
  have internal (a b : Fin n × Fin 2) : decide (a.1=b.1 ∧ a.2≠b.2)=decide (b.1=a.1 ∧ b.2≠a.2) := by
    simp only [ne_eq,eq_comm]
  simp only [adjacent,portAdjacent,internal,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]

def targetGraph (linked : Bool) (g : DirectedSplit.Instance) : HamiltonianEncoding.Instance :=
  ⟨g.n*2,false,adjacent linked g.adjacent⟩

def identity (n : Nat) : Permutation n := ⟨id,⟨fun _ _ same => same,fun v => ⟨v,rfl⟩⟩⟩

def twoCycle : DirectedSplit.Instance := ⟨2,fun u v => u != v⟩

theorem two_cycle_positive : Nonempty (Solutions DirectedSplit.problem twoCycle) :=
  ⟨⟨identity 2,by
    change Valid (fun u v : Fin 2 => u != v) true (by decide) (identity 2)
    unfold Valid Rooted Traversal Oriented
    decide⟩⟩

theorem unlinked_negative (w : Solutions HamiltonianEncoding.problem (targetGraph false twoCycle)) : False := by
  have valid := w.property
  change Valid (adjacent false twoCycle.adjacent) false (by decide) w.val at valid
  exact degree_one_impossible (by decide) (adjacent false (fun u v : Fin 2 => u != v))
    (symmetric false _) 0 3 (by decide) w.val valid.2.1

def starAdjacent (u v : Fin 3) : Bool :=
  (u.val == 0 && v.val != 0) || (v.val == 0 && u.val != 0)

theorem star_symmetric (u v : Fin 3) : starAdjacent u v=starAdjacent v u := by
  simp only [starAdjacent,Bool.or_comm]

def star : DirectedSplit.Instance := ⟨3,starAdjacent⟩

theorem star_negative (w : Solutions DirectedSplit.problem star) : False := by
  have valid := w.property
  change Valid starAdjacent true (by decide) w.val at valid
  exact degree_one_impossible (by decide) starAdjacent star_symmetric 1 0 (by decide) w.val valid.2.1

def swap13 (i : Fin 6) : Fin 6 := if i=1 then 3 else if i=3 then 1 else i

theorem swap13_twice (i : Fin 6) : swap13 (swap13 i)=i := by
  by_cases one : i=1
  · simp [swap13,one]
  · by_cases three : i=3
    · simp [swap13,one,three]
    · simp [swap13,one,three]

def starCycle : Permutation 6 := ⟨swap13,⟨by
  intro i j same
  have back := congrArg swap13 same
  simpa only [swap13_twice] using back,fun v => ⟨swap13 v,swap13_twice v⟩⟩⟩

theorem linked_positive : Nonempty (Solutions HamiltonianEncoding.problem (targetGraph true star)) :=
  ⟨⟨starCycle,by
    change Valid (adjacent true starAdjacent) false (by decide) starCycle
    unfold Valid Rooted Traversal Oriented
    decide⟩⟩

theorem no_decision (linked : Bool) :
    ¬∃ r : DecisionReduction DirectedSplit.problem HamiltonianEncoding.problem, r.map=targetGraph linked := by
  intro ⟨r,sameMap⟩
  cases linked with
  | false =>
    have correct := r.correct twoCycle
    rw [sameMap] at correct
    obtain ⟨w⟩ := correct.mp two_cycle_positive
    exact unlinked_negative w
  | true =>
    have correct := r.correct star
    rw [sameMap] at correct
    obtain ⟨w⟩ := correct.mpr linked_positive
    exact star_negative w

theorem no_exact (linked : Bool) :
    ¬∃ r : ParsimoniousReduction DirectedSplit.problem HamiltonianEncoding.problem, r.map=targetGraph linked := by
  intro ⟨r,sameMap⟩
  exact no_decision linked ⟨r.toDecision,sameMap⟩

theorem no_uniform (linked : Bool) :
    ¬∃ r : UniformReduction DirectedSplit.problem HamiltonianEncoding.problem, r.map=targetGraph linked := by
  intro ⟨r,sameMap⟩
  exact no_decision linked ⟨r.toDecision,sameMap⟩

theorem two_vertex_signature (table : Fin 2 → Fin 2 → Bool)
    (symmetry : ∀ u v, table u v=table v u) (noLoops : ∀ u, table u u=false) :
    ∀ u v, table u v=(if u=v then false else table 0 1) := by
  have two (u : Fin 2) : u=0 ∨ u=1 := by
    by_cases zero : u=0
    · exact Or.inl zero
    · exact Or.inr (Fin.ext (by have := u.isLt; have := Fin.val_ne_iff.mpr zero; omega))
  intro u v
  rcases two u with hu | hu <;> rcases two v with hv | hv
  · simp [hu,hv,noLoops]
  · simp [hu,hv]
  · simp [hu,hv,symmetry]
  · simp [hu,hv,noLoops]

end NPFormal.TwoPortObstruction
