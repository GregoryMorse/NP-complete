import NPFormal.PrivateLayout
import NPFormal.FlatPadding
import NPFormal.OR4Occurrence
set_option linter.unusedSimpArgs false

namespace NPFormal.OR4Compiler
open GadgetSubstitution

theorem homogeneous (cs : Complexity.SAT.CNF) (width : ∀ c ∈ cs, c.length=4) :
    FlatCompiler.auxiliaries cs=cs.length ∧ FlatCompiler.literals cs=4*cs.length := by
  induction cs with
  | nil => simp [FlatCompiler.auxiliaries,FlatCompiler.literals]
  | cons c cs ih =>
    have hc := width c (by simp)
    have ht := ih (fun row hr => width row (by simp [hr]))
    simp only [FlatCompiler.auxiliaries,FlatCompiler.literals,List.map_cons,List.sum_cons,
      FlatCompiler.extra,List.length_cons] at *
    omega

theorem input_width (f : NPFormal.CNF) (width : ∀ c ∈ f.clauses, c.length=4) :
    ∀ c ∈ PalomarBridge.formula f, c.length=4 := by
  intro row hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  simpa using width c hc

/-- The concrete Python-compatible forward-prefix compiler attains the
    retained-port OR4 block bounds at every formula size, including m=0. -/
theorem exact_parameters (f : NPFormal.CNF) (width : ∀ c ∈ f.clauses, c.length=4) :
    (FlatCompiler.output f).1=f.n+f.clauses.length ∧
    (FlatCompiler.output f).2.length=4*f.clauses.length ∧
    FlatCompiler.literals (FlatCompiler.output f).2=10*f.clauses.length ∧
    (∀ c ∈ (FlatCompiler.output f).2, c.length≤3) ∧
      FlatCompiler.Below (FlatCompiler.output f).1 (FlatCompiler.output f).2 := by
  have input := homogeneous (PalomarBridge.formula f) (input_width f width)
  have count : (PalomarBridge.formula f).length=f.clauses.length := by simp [PalomarBridge.formula]
  have output := FlatCompiler.output_parameters f
  dsimp only at output
  rw [input.1,input.2,count] at output
  exact ⟨output.1,by omega,by omega,output.2.2.2⟩

def strictOutput (f : NPFormal.CNF) : Nat × Complexity.SAT.CNF :=
  ((FlatCompiler.output f).1+1,(FlatCompiler.output f).2)

def strictWitnesses (f : NPFormal.CNF) :
    WitnessEquiv (FiniteModels.Model (strictOutput f).1 (strictOutput f).2)
      (FiniteModels.Model f.n (PalomarBridge.formula f) × Bool) :=
  (FlatPadding.witnesses _ _ (FlatCompiler.output_parameters f).2.2.2.2).trans
    ((FiniteModels.compilerEquiv f).symm.product (WitnessEquiv.refl Bool))

theorem strict_count (f : NPFormal.CNF) :
    EncodingBounds.modelCount (strictOutput f).1 (strictOutput f).2 =
      EncodingBounds.modelCount f.n (PalomarBridge.formula f)*2 := by
  rw [strictOutput,FlatPadding.count_factor _ _ (FlatCompiler.output_parameters f).2.2.2.2,
    FiniteModels.compiled_count]

theorem strict_parameters (f : NPFormal.CNF) (width : ∀ c ∈ f.clauses, c.length=4) :
    (strictOutput f).1=f.n+f.clauses.length+1 ∧
    (strictOutput f).2.length=4*f.clauses.length ∧
    FlatCompiler.literals (strictOutput f).2=10*f.clauses.length := by
  have exactSize := exact_parameters f width
  exact ⟨by simp only [strictOutput,exactSize.1],exactSize.2.1,exactSize.2.2.1⟩

def wired (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin 4) (Fin (h i))))
    (ports : Fin m → Fin 4 → Signed (Fin n)) :=
  fun i => substitute (PrivateLayout.wire (ports i)) (rows i)

def Source (n m : Nat) (ports : Fin m → Fin 4 → Signed (Fin n)) (x : Fin n → Bool) : Prop :=
  ∀ i, OR4Bounds.source (fun j => (ports i j).eval x)=true

theorem positive_fiber (h : Nat) (rows : Formula (Sum (Fin 4) (Fin h))) (a : Fin 4 → Bool) :
    0<OR4Bounds.count h rows a ↔ ∃ y, evaluate .cnf rows (Sum.elim a y)=true := by
  constructor
  · intro positive
    obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos positive
    exact ⟨y,(List.mem_filter.mp hy).2⟩
  · rintro ⟨y,valid⟩
    exact List.length_pos_of_mem
      (List.mem_filter.mpr ⟨(CanonicalColumns.columns h).complete y,valid⟩)

theorem decision_semantics (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin 4) (Fin (h i))))
    (ports : Fin m → Fin 4 → Signed (Fin n))
    (valid : ∀ i, OR4CoreBounds.Decision (h i) (rows i)) :
    Nonempty (PrivateLayout.Models n m h (wired n m h rows ports)) ↔
      Nonempty {x // Source n m ports x} := by
  apply PrivateLayout.decision
  · intro x ys satisfied i
    apply ((valid i).2 _).mp
    apply (positive_fiber _ _ _).mpr
    refine ⟨ys i,?_⟩
    have hi := satisfied i
    simpa only [wired,PrivateLayout.wire_semantics] using hi
  · intro x i
    have positive := ((valid i).2 _).mpr (x.property i)
    obtain ⟨y,hy⟩ := (positive_fiber _ _ _).mp positive
    exact ⟨⟨y,by simpa only [wired,PrivateLayout.wire_semantics] using hy⟩⟩

/-- These are exact statistics of an ordinary, flattened, independently
    allocated competitor, even when its signed source wiring aliases ports. -/
theorem competitor_parameters (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin 4) (Fin (h i))))
    (ports : Fin m → Fin 4 → Signed (Fin n)) :
    (PrivateLayout.emit n m h (wired n m h rows ports)).length =
      PrivateBlocks.sum m (fun i => (rows i).length) ∧
    ((PrivateLayout.emit n m h (wired n m h rows ports)).map List.length).sum =
      PrivateBlocks.sum m (fun i => ((rows i).map List.length).sum) := by
  constructor
  · simpa only [wired,substitute,List.length_map] using
      PrivateLayout.emit_clauses n m h (wired n m h rows ports)
  · simpa only [wired,substitute,List.map_map,Function.comp_def,List.length_map] using
      PrivateLayout.emit_occurrences n m h (wired n m h rows ports)

theorem decision_compiler_parameters (n m : Nat)
    (ports : Fin m → Fin 4 → Signed (Fin n)) :
    n+PrivateBlocks.sum m (fun _ => 1)=n+m ∧
    (PrivateLayout.emit n m (fun _ => 1) (wired n m (fun _ => 1)
      (fun _ => OR4Bounds.decisionRows) ports)).length=2*m ∧
    ((PrivateLayout.emit n m (fun _ => 1) (wired n m (fun _ => 1)
      (fun _ => OR4Bounds.decisionRows) ports)).map List.length).sum=6*m := by
  have costs := competitor_parameters n m (fun _ => 1) (fun _ => OR4Bounds.decisionRows) ports
  simp only [OR4CoreBounds.decision_parameters.1,OR4CoreBounds.decision_parameters.2,
    PrivateBlocks.sum_constant,Nat.mul_one] at costs ⊢
  exact ⟨True.intro,by omega,by omega⟩

/-- Optimality is scoped to raw, independent, four-port uniform templates.
    No helpers are shared and no clauses/literals are removed after wiring. -/
theorem uniform_lower (n m : Nat) (h q : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin 4) (Fin (h i))))
    (positive : ∀ i, 0<q i) (valid : ∀ i, OR4Bounds.Uniform (h i) (q i) (rows i)) :
    n+m≤n+PrivateBlocks.sum m h ∧
    4*m≤PrivateBlocks.sum m (fun i => (rows i).length) ∧
    10*m≤PrivateBlocks.sum m (fun i => ((rows i).map List.length).sum) := by
  have helper := PrivateBlocks.sum_mono m (fun _ => 1) h
    (fun i => OR4Bounds.minimum_helpers _ _ _ (positive i) (valid i))
  have clauses := PrivateBlocks.sum_mono m (fun _ => 4) (fun i => (rows i).length)
    (fun i => (OR4Occurrence.uniform_size_bounds _ _ (positive i) _ (valid i)).2.1)
  have slots := PrivateBlocks.sum_mono m (fun _ => 10) (fun i => ((rows i).map List.length).sum)
    (fun i => (OR4Occurrence.uniform_size_bounds _ _ (positive i) _ (valid i)).2.2)
  simp only [PrivateBlocks.sum_constant,Nat.mul_one] at helper clauses slots
  exact ⟨by omega,by omega,by omega⟩

theorem decision_lower (n m : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin 4) (Fin (h i))))
    (valid : ∀ i, OR4CoreBounds.Decision (h i) (rows i)) :
    n+m≤n+PrivateBlocks.sum m h ∧
    2*m≤PrivateBlocks.sum m (fun i => (rows i).length) ∧
    6*m≤PrivateBlocks.sum m (fun i => ((rows i).map List.length).sum) := by
  have helper := PrivateBlocks.sum_mono m (fun _ => 1) h (fun i => by
    have hi := (OR4CoreBounds.decision_size_optimum _ _ (valid i)).1
    omega)
  have clauses := PrivateBlocks.sum_mono m (fun _ => 2) (fun i => (rows i).length)
    (fun i => (OR4CoreBounds.decision_size_optimum _ _ (valid i)).2.1)
  have slots := PrivateBlocks.sum_mono m (fun _ => 6) (fun i => ((rows i).map List.length).sum)
    (fun i => (OR4CoreBounds.decision_size_optimum _ _ (valid i)).2.2)
  simp only [PrivateBlocks.sum_constant,Nat.mul_one] at helper clauses slots
  exact ⟨by omega,by omega,by omega⟩

/-- Compare the actual forward-ID compiler with an emitted signed-wiring
    competitor; the latter's parameter decomposition is proved, not assumed. -/
theorem exact_optimal_in_class (f : NPFormal.CNF) (width : ∀ c ∈ f.clauses, c.length=4)
    (h q : Fin f.clauses.length → Nat)
    (rows : (i : Fin f.clauses.length) → Formula (Sum (Fin 4) (Fin (h i))))
    (ports : Fin f.clauses.length → Fin 4 → Signed (Fin f.n))
    (positive : ∀ i, 0<q i) (valid : ∀ i, OR4Bounds.Uniform (h i) (q i) (rows i)) :
    (FlatCompiler.output f).1≤f.n+PrivateBlocks.sum f.clauses.length h ∧
    (FlatCompiler.output f).2.length≤
      (PrivateLayout.emit f.n f.clauses.length h (wired _ _ h rows ports)).length ∧
    FlatCompiler.literals (FlatCompiler.output f).2≤
      ((PrivateLayout.emit f.n f.clauses.length h (wired _ _ h rows ports)).map List.length).sum := by
  have sizes := exact_parameters f width
  have costs := competitor_parameters f.n f.clauses.length h rows ports
  rw [sizes.1,sizes.2.1,sizes.2.2.1,costs.1,costs.2]
  exact uniform_lower f.n f.clauses.length h q rows positive valid

theorem sum_one_rigid (m : Nat) (h : Fin m → Nat)
    (lower : ∀ i, 1≤h i) (upper : PrivateBlocks.sum m h≤m) : ∀ i, h i=1 := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    have previous := PrivateBlocks.sum_mono m (fun _ => 1) (fun i => h i.castSucc)
      (fun i => lower i.castSucc)
    simp only [PrivateBlocks.sum_constant,Nat.mul_one] at previous
    have last := lower (Fin.last m)
    change h (Fin.last m)+PrivateBlocks.sum m (fun i => h i.castSucc)≤m+1 at upper
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · omega
    · exact ih (fun j => h j.castSucc) (fun j => lower j.castSucc) (by omega) j

/-- A single global free tag is cheaper than repeating the division bit in
    every block. Strictness forces at least one bit beyond the m exact helpers. -/
theorem strict_helper_lower (m r : Nat) (h q : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin 4) (Fin (h i))))
    (positive : ∀ i, 0<q i) (valid : ∀ i, OR4Bounds.Uniform (h i) (q i) (rows i))
    (strict : 1<2^r*PrivateBlocks.product m q) : m+1≤r+PrivateBlocks.sum m h := by
  have lower : ∀ i, 1≤h i := fun i => OR4Bounds.minimum_helpers _ _ _ (positive i) (valid i)
  have sumLower := PrivateBlocks.sum_mono m (fun _ => 1) h lower
  simp only [PrivateBlocks.sum_constant,Nat.mul_one] at sumLower
  apply Classical.byContradiction
  intro fail
  have upper : r+PrivateBlocks.sum m h≤m := by omega
  have zero : r=0 := by omega
  have one := sum_one_rigid m h lower (by omega)
  have factors : q=(fun _ => 1) := by
    funext i
    have notStrict : ¬1<q i := by
      intro large
      have bound := OR4Bounds.minimum_strict_helpers _ _ _ large (valid i)
      rw [one i] at bound
      omega
    have pos := positive i
    omega
  rw [zero,factors,PrivateBlocks.product_constant,Nat.one_pow] at strict
  simp at strict

theorem strict_optimal_in_class (f : NPFormal.CNF) (width : ∀ c ∈ f.clauses, c.length=4)
    (r : Nat) (h q : Fin f.clauses.length → Nat)
    (rows : (i : Fin f.clauses.length) → Formula (Sum (Fin 4) (Fin (h i))))
    (ports : Fin f.clauses.length → Fin 4 → Signed (Fin f.n))
    (positive : ∀ i, 0<q i) (valid : ∀ i, OR4Bounds.Uniform (h i) (q i) (rows i))
    (strict : 1<2^r*PrivateBlocks.product f.clauses.length q) :
    (strictOutput f).1≤f.n+PrivateBlocks.sum f.clauses.length h+r ∧
    (strictOutput f).2.length≤
      (PrivateLayout.emit f.n f.clauses.length h (wired _ _ h rows ports)).length ∧
    FlatCompiler.literals (strictOutput f).2≤
      ((PrivateLayout.emit f.n f.clauses.length h (wired _ _ h rows ports)).map List.length).sum := by
  have sizes := strict_parameters f width
  have costs := competitor_parameters f.n f.clauses.length h rows ports
  have localBounds := uniform_lower f.n f.clauses.length h q rows positive valid
  have helpers := strict_helper_lower f.clauses.length r h q rows positive valid strict
  rw [sizes.1,sizes.2.1,sizes.2.2,costs.1,costs.2]
  exact ⟨by omega,localBounds.2⟩

end NPFormal.OR4Compiler
