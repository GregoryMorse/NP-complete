import AtlasBasis

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasCNF
open AtlasBasis LocalTupleClauses

variable {n : Nat}
abbrev Row (n : Nat) := List (Literal n)

def sub (xs ys : Row n) : Bool :=
  xs.all (fun x => ys.any (fun y => decide (x=y)))

theorem sub_iff (xs ys : Row n) : sub xs ys = true ↔ xs ⊆ ys := by
  simp only [sub, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h a ha
    obtain ⟨_, hb, rfl⟩ := h a ha
    exact hb
  · exact fun h a ha => ⟨a, h ha, rfl⟩

theorem laws : OrderLaws (@sub n) where
  refl _ := (sub_iff _ _).mpr (fun _ h => h)
  trans h g := (sub_iff _ _).mpr (fun _ hx => (sub_iff _ _).mp g ((sub_iff _ _).mp h hx))

def rows (p : CNF) : List (Row p.n) := basis sub (clauses p)
def simplify (p : CNF) : CNF := ⟨p.n, rows p⟩

theorem no_duplicates (p : CNF) (r : Row p.n) (mem : r ∈ clauses p) : r.Nodup := by
  have unique := unique_variables p r mem
  exact List.Pairwise.imp (fun h equal => h (congrArg Literal.index equal))
    (List.pairwise_map.mp unique)

theorem width (p : CNF) (r : Row p.n) (mem : r ∈ rows p) :
    ∃ c ∈ p.clauses, r.length ≤ c.length := by
  have seen := (computed laws (clauses p)).1 mem
  obtain ⟨c, hc, _, eq⟩ := (normalized_member p r).mp seen
  exact ⟨c, hc, (no_duplicates p r seen).length_le_of_subset
    (by rw [← eq]; exact fun a ha => (clause_member c a).mp ha)⟩

/-- Literal incidence, not the order of the records, controls acceptance. -/
theorem satisfied (p : CNF) (w : Fin p.n → Bool) : (simplify p).Satisfied w ↔ p.Satisfied w := by
  refine Iff.trans ?_ (LocalTupleClauses.satisfied p w)
  apply (PalomarBridge.satisfied_iff_all (simplify p) w).trans
  apply Iff.trans ?_ (PalomarBridge.satisfied_iff_all (output p) w).symm
  change ((rows p).all fun c => c.any fun l => l.eval w) = true ↔
    ((clauses p).all fun c => c.any fun l => l.eval w) = true
  simp only [List.all_eq_true, List.any_eq_true]
  obtain ⟨keep, covers, _⟩ := computed laws (clauses p)
  constructor
  · intro h c hc
    obtain ⟨a, ha, stronger⟩ := covers _ hc
    obtain ⟨l, hl, ok⟩ := h a ha
    exact ⟨l, (sub_iff _ _).mp stronger hl, ok⟩
  · exact fun h c hc => h c (keep hc)

def exactSat : ParsimoniousReduction satProblem satProblem where
  map := simplify
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (fun w => (satisfied p w).symm)

def exactThree : ParsimoniousReduction NumericRoutes.threeSatProblem NumericRoutes.threeSatProblem where
  map p := ⟨simplify p.val, by
    intro r hr
    obtain ⟨c, hc, small⟩ := width p.val r hr
    exact Nat.le_trans small (p.property c hc)⟩
  witnesses p := exactSat.witnesses p.val

theorem counts (p : CNF) [BEq (Solutions satProblem (simplify p))]
    [LawfulBEq (Solutions satProblem (simplify p))]
    (a : Enumeration (Solutions satProblem p)) (b : Enumeration (Solutions satProblem (simplify p))) :
    a.values.length = b.values.length :=
  witness_count_eq (B := Solutions satProblem (simplify p)) (exactSat.witnesses p) a b

/-- Allow alternate rows, including repeated positions. Each side has to
    justify every row of the other by a single subclause. -/
structure Competes (p : CNF) (other : List (Row p.n)) : Prop where
  sound : Justifies sub (clauses p) other
  complete : Justifies sub other (clauses p)

theorem attains (p : CNF) : Competes p (rows p) := by
  obtain ⟨subset, covers, _⟩ := computed laws (clauses p)
  exact ⟨fun x hx => ⟨x, subset hx, laws.refl x⟩, covers⟩

def cost (price : Nat → Nat) (rs : List (Row n)) : Nat :=
  (rs.map (fun r => price r.length)).sum

theorem minimum_cost (p : CNF) (other : List (Row p.n)) (c : Competes p other)
    (price : Nat → Nat) (monotone : ∀ a b, a ≤ b → price a ≤ price b) :
    cost price (rows p) ≤ cost price other := by
  apply minimum laws _ _ c.sound c.complete (fun r => price r.length)
  intro x hx y xy _
  exact monotone _ _ ((no_duplicates p x hx).length_le_of_subset ((sub_iff _ _).mp xy))

theorem length_minimum (p : CNF) (other : List (Row p.n)) (c : Competes p other) :
    (rows p).length ≤ other.length := by
  have one (xs : List (Row p.n)) : cost (fun _ => 1) xs = xs.length := by
    unfold cost
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_comm]
  simpa only [one] using minimum_cost p other c (fun _ => 1) (fun _ _ _ => Nat.le_refl 1)

theorem size_minimum (p : CNF) (other : List (Row p.n)) (c : Competes p other) :
    (rows p).length ≤ other.length ∧ cost id (rows p) ≤ cost id other :=
  ⟨length_minimum p other c, minimum_cost p other c id (fun _ _ h => h)⟩

end NPFormal.AtlasCNF
