import NPFormal.Numeric.PartitionPolicy
import Init.Data.Vector.OfFn
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MemoizedPartition
open NumericILP (SumInstance sumProblem)
open ReductionChoice (Candidate)

/-- Store the vector in the returned instance's lookup closure. Returning a
    curried lookup alone can defer vector construction to each application. -/
def pack {n : Nat} (items : Fin n → Nat) (goal : Nat) : SumInstance :=
  let values := Vector.ofFn items
  SumFields.pack (fun i : Fin n => values[i.val]) goal

theorem pack_eq {n : Nat} (items : Fin n → Nat) (goal : Nat) :
    pack items goal = SumFields.pack items goal := by
  have reads : (fun i : Fin n => (Vector.ofFn items)[i.val]) = items := by
    funext i
    simp
  exact congrArg (fun a => SumFields.pack a goal) reads

/-- With no zero slots, the expansion keeps the original item coordinates. -/
theorem kept_coordinates {n m : Nat} (layout : ZeroLayout.Pattern n m) (base : Nat)
    (absent : ZeroLayout.zeros layout = 0) :
    ∃ same : m = n, ZeroLayout.expanded layout base = fun i =>
      ZeroLayout.source layout (Fin.cast same i) := by
  induction layout with
  | empty => exact ⟨rfl, rfl⟩
  | keep value positive tail ih =>
    obtain ⟨same, reads⟩ := ih absent
    let lengths := congrArg (fun k : Nat => k+1) same
    refine ⟨lengths, ?_⟩
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    have successor : Fin.cast lengths i.succ = (Fin.cast same i).succ := Fin.ext rfl
    rw [successor]
    simpa only [ZeroLayout.expanded, ZeroLayout.source, Fin.cases_succ] using congrFun reads i
  | zero tail ih =>
    change ZeroLayout.zeros tail + 1 = 0 at absent
    omega

theorem kept_pack {n m : Nat} (layout : ZeroLayout.Pattern n m) (base goal : Nat)
    (absent : ZeroLayout.zeros layout = 0) :
    SumFields.pack (ZeroLayout.expanded layout base) goal =
      SumFields.pack (ZeroLayout.source layout) goal := by
  obtain ⟨same, reads⟩ := kept_coordinates layout base absent
  subst m
  rw [reads]
  rfl

theorem zero_without_tags (p : SumInstance) (absent : ZeroSum.zeroCount p = 0) :
    ZeroSum.output p = SumFields.pack p.items p.target := by
  have goal : (ZeroSum.output p).target = p.target := by
    rw [(ZeroSum.parameters p).2.1]
    simp [ZeroSum.tagMass, absent]
  unfold ZeroSum.output
  rw [kept_pack _ _ _ absent, (ZeroSum.description p).original]
  change SumFields.pack p.items (ZeroSum.output p).target = _
  rw [goal]

def zeroFree (p : SumInstance) : Prop := (SumNormalize.itemData p).count 0 = 0

instance (p : SumInstance) : Decidable (zeroFree p) := by
  unfold zeroFree
  infer_instance

/-- Share the zero layout and materialize its items before choosing a
    partition layout. Both stages read the same normalized item vector. -/
def taggedOutput (p : SumInstance) : SumInstance :=
  let pattern := (ZeroSum.description p).pattern
  let base := ZeroSound.base pattern p.target
  pack (ZeroLayout.expanded pattern base) (ZeroSound.goal pattern p.target)

def zeroOutput (p : SumInstance) : SumInstance :=
  if zeroFree p then pack p.items p.target else taggedOutput p

theorem zero_output_eq (p : SumInstance) : zeroOutput p = ZeroSum.output p := by
  by_cases free : zeroFree p
  · rw [zeroOutput, ite_eq_left free, pack_eq]
    exact (zero_without_tags p ((ZeroSum.zero_count p).trans free)).symm
  · simp only [zeroOutput, ite_eq_right free, taggedOutput, pack_eq, ZeroSum.output]

theorem zero_positive (p : SumInstance) : ∀ i, 0 < (zeroOutput p).items i := by
  rw [zero_output_eq]
  exact ZeroSum.positive_items p

def zeroWitnesses (p : SumInstance) :
    WitnessEquiv (Solutions sumProblem p) (Solutions sumProblem (zeroOutput p)) :=
  if free : zeroFree p then by
    rw [zeroOutput, ite_eq_left free, pack_eq]
    exact WitnessEquiv.refl _
  else by
    rw [zero_output_eq]
    exact ZeroSum.witnesses p

/-- Store the finished weights as well. A single-anchor layout can compute
    the anchor sum before dispatching each indexed lookup. -/
def materialize (q : PartitionSum.Instance) : PartitionSum.Instance :=
  let values := Vector.ofFn q.items
  let items := fun i : Fin q.n => values[i.val]
  have reads : items = q.items := by
    funext i
    simp [items, values]
  { q with items := items
           itemsFit := by rw [reads]; exact q.itemsFit
           itemsPositive := by rw [reads]; exact q.itemsPositive }

theorem materialize_eq (q : PartitionSum.Instance) : materialize q = q := by
  cases q
  simp [materialize]

def expanded (p : SumInstance) : Candidate sumProblem PartitionSum.problem p :=
  let output := PartitionForward.positive (zeroOutput p) (zero_positive p)
  let law := congrArg (fun q : PartitionSum.Instance =>
    WitnessEquiv (Solutions sumProblem p) (Solutions PartitionSum.problem q))
    (materialize_eq output.destination)
  ⟨materialize output.destination, Eq.mpr law ((zeroWitnesses p).trans output.witnesses)⟩

def early (p : SumInstance) : Prop :=
  p.n = 3 ∨ PartitionCore.mass p.items < p.target ∨ (p.n = 0 ∧ p.target = 0)

instance (p : SumInstance) : Decidable (early p) := by
  unfold early
  infer_instance

/-- Delegate the special-size and constant cases to the existing policy. -/
def candidate (p : SumInstance) : Candidate sumProblem PartitionSum.problem p :=
  if early p then PartitionPolicy.candidate p else expanded p

theorem output_eq (p : SumInstance) : (candidate p).destination = PartitionPolicy.output p := by
  by_cases h : early p
  · simp [candidate, h, PartitionPolicy.output]
  · have dimension : p.n ≠ 3 := fun e => h (Or.inl e)
    have fits : ¬ PartitionCore.mass p.items < p.target := fun e => h (Or.inr (Or.inl e))
    have nonempty : ¬ (p.n = 0 ∧ p.target = 0) := fun e => h (Or.inr (Or.inr e))
    rw [candidate, ite_eq_right h, PartitionPolicy.fallback p (fun e => dimension e.1)]
    simp only [PartitionForward.output, PartitionForward.candidate, dite_eq_right fits, dite_eq_right nonempty]
    have equal : (⟨zeroOutput p, zero_positive p⟩ : {q : SumInstance // ∀ i, 0 < q.items i}) =
        ⟨ZeroSum.output p, ZeroSum.positive_items p⟩ := Subtype.ext (zero_output_eq p)
    exact (materialize_eq _).trans (congrArg (fun q : {q : SumInstance // ∀ i, 0 < q.items i} =>
      (PartitionForward.positive q.val q.property).destination) equal)

def reduction : ParsimoniousReduction sumProblem PartitionSum.problem :=
  ReductionChoice.reduction candidate

end NPFormal.MemoizedPartition
