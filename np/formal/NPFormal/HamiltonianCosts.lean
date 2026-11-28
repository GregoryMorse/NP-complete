import NPFormal.WeightedTours
import NPFormal.SymmetricGraphs
import NPFormal.FiniteGraphCounts
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.HamiltonianCosts
open PermutationMatrix HamiltonianMatrix

def base (zeroOne : Bool) : Nat := if zeroOne then 0 else 1

def weight (zeroOne : Bool) (g : SymmetricGraphs.Instance) (u v : Fin g.n) : Nat :=
  if u=v then 0 else WeightedCosts.affine (base zeroOne) 1 (g.adjacent u v)

def output (zeroOne : Bool) (g : SymmetricGraphs.Instance) : WeightedTours.Instance where
  n := g.n
  weight := weight zeroOne g
  budget := g.n*base zeroOne
  weightBits := if zeroOne then 1 else 2
  budgetBits := if zeroOne then 1 else BinaryWidths.width g.n
  weightBitsPositive := by cases zeroOne <;> decide
  budgetBitsPositive := by cases zeroOne <;> simp [BinaryWidths.positive]
  weightsFit u v := by
    by_cases same : u=v
    · cases zeroOne <;> simp [weight,same]
    · cases zeroOne <;> cases valid : g.adjacent u v <;> simp [weight,base,WeightedCosts.affine,same,valid]
  budgetFits := by
    cases zeroOne with
    | false => simpa [base] using BinaryWidths.fits g.n
    | true => simp [base]
  symmetric u v := by
    by_cases same : u=v
    · subst v; rfl
    · simp [weight,same,Ne.symm same,g.symmetric]
  diagonal u := by simp [weight]

theorem cost_formula (zeroOne : Bool) (g : SymmetricGraphs.Instance) (large : 2≤g.n) (p : Permutation g.n) :
    WeightedTours.cost (output zeroOne g) p=FiniteRegions.mass (List.finRange g.n)
      (fun i => WeightedCosts.affine (base zeroOne) 1 (g.adjacent (p.val i) (p.val (next i)))) := by
  apply FiniteRegions.mass_congr
  intro i
  have different : p.val i≠p.val (next i) := by
    intro same
    exact next_ne large i (p.property.1 _ _ same).symm
  change weight zeroOne g (p.val i) (p.val (next i))=_
  simp [weight,different]

theorem cost_traversal (zeroOne : Bool) (g : SymmetricGraphs.Instance) (large : 2≤g.n) (p : Permutation g.n) :
    WeightedTours.cost (output zeroOne g) p≤(output zeroOne g).budget ↔ Traversal g.adjacent p.val := by
  rw [cost_formula zeroOne g large p]
  have cost := WeightedCosts.affine_tight (List.finRange g.n)
    (fun i => g.adjacent (p.val i) (p.val (next i))) (base zeroOne) 1 (by decide)
  simpa only [output,List.length_finRange,List.mem_finRange,forall_const,HamiltonianMatrix.Traversal] using cost

theorem accepts_equiv (zeroOne : Bool) (g : SymmetricGraphs.Instance) (p : Permutation g.n) :
    HamiltonianEncoding.accepts (SymmetricGraphs.graph g) p ↔ WeightedTours.accepts (output zeroOne g) p := by
  by_cases large : 3≤g.n
  · have sourceForm : HamiltonianEncoding.accepts (SymmetricGraphs.graph g) p ↔
        HamiltonianMatrix.Valid g.adjacent false large p := by
      simp [HamiltonianEncoding.accepts,SymmetricGraphs.graph,large]
    have targetForm : WeightedTours.accepts (output zeroOne g) p ↔
        WeightedTours.Valid (output zeroOne g) large p := by
      simp [WeightedTours.accepts,output,large]
    rw [sourceForm,targetForm]
    constructor
    · intro valid
      exact ⟨valid.1,(cost_traversal zeroOne g (by omega) p).mpr valid.2.1,valid.2.2 rfl⟩
    · intro valid
      exact ⟨valid.1,(cost_traversal zeroOne g (by omega) p).mp valid.2.1,fun _ => valid.2.2⟩
  · simp [HamiltonianEncoding.accepts,SymmetricGraphs.graph,WeightedTours.accepts,output,large]

def reduction (zeroOne : Bool) : ParsimoniousReduction SymmetricGraphs.problem WeightedTours.problem where
  map := output zeroOne
  witnesses g := {
    encode w := ⟨w.val,(accepts_equiv zeroOne g w.val).mp w.property⟩
    decode w := ⟨w.val,(accepts_equiv zeroOne g w.val).mpr w.property⟩
    decode_encode _ := rfl
    encode_decode _ := rfl }

theorem zero_one_parameters (g : SymmetricGraphs.Instance) :
    (output true g).n=g.n ∧ (output true g).weightBits=1 ∧
      (output true g).budget=0 ∧ (output true g).budgetBits=1 ∧
      WeightedTours.payload (output true g)=g.n*(g.n-1)/2+1 := by
  simp [output,base,WeightedTours.payload,WeightedTours.pairs]

theorem metric_parameters (g : SymmetricGraphs.Instance) :
    (output false g).n=g.n ∧ (output false g).weightBits=2 ∧
      (output false g).budget=g.n ∧ (output false g).budgetBits=BinaryWidths.width g.n ∧
      WeightedTours.payload (output false g)=g.n*(g.n-1)/2*2+BinaryWidths.width g.n := by
  simp [output,base,WeightedTours.payload,WeightedTours.pairs]

theorem metric_triangle (g : SymmetricGraphs.Instance) (u v w : Fin g.n) :
    (output false g).weight u w≤(output false g).weight u v+(output false g).weight v w := by
  by_cases sameLeft : u=v
  · subst v; simp [output,weight]
  · by_cases sameRight : v=w
    · subst w; simp [output,weight]
    · have first : 1≤weight false g u v := by
        cases edge : g.adjacent u v <;> simp [weight,base,WeightedCosts.affine,sameLeft,edge]
      have second : 1≤weight false g v w := by
        cases edge : g.adjacent v w <;> simp [weight,base,WeightedCosts.affine,sameRight,edge]
      have atMost : weight false g u w≤2 := by
        by_cases same : u=w
        · simp [weight,same]
        · cases edge : g.adjacent u w <;> simp [weight,base,WeightedCosts.affine,same,edge]
      change weight false g u w≤weight false g u v+weight false g v w
      omega

theorem metric_positive (g : SymmetricGraphs.Instance) (u v : Fin g.n) (different : u≠v) :
    0<(output false g).weight u v := by
  cases edge : g.adjacent u v <;> simp [output,weight,base,WeightedCosts.affine,different,edge]

theorem pairs_monotone (n N : Nat) (bound : n≤N) : n*(n-1)/2≤N*(N-1)/2 :=
  Nat.div_le_div_right (Nat.mul_le_mul bound (Nat.sub_le_sub_right bound 1))

theorem unsigned_format_optimum (g : SymmetricGraphs.Instance) (target : WeightedTours.Instance)
    (retain : Fin g.n → Fin target.n) (injective : ∀ a b, retain a=retain b → a=b) :
    (output true g).n≤target.n ∧ WeightedTours.pairs (output true g)≤WeightedTours.pairs target ∧
      (output true g).weightBits≤target.weightBits ∧ (output true g).budgetBits≤target.budgetBits ∧
      WeightedTours.payload (output true g)≤WeightedTours.payload target := by
  have vertices := FiniteGraphCounts.retained_vertices retain injective
  have pairs := pairs_monotone g.n target.n vertices
  have weightWidth := target.weightBitsPositive
  have budgetWidth := target.budgetBitsPositive
  have expanded : WeightedTours.pairs target≤WeightedTours.pairs target*target.weightBits := by
    have bound := Nat.mul_le_mul_left (WeightedTours.pairs target) (show 1≤target.weightBits by omega)
    simpa only [Nat.mul_one] using bound
  refine ⟨vertices,pairs,by change 1≤target.weightBits; omega,by change 1≤target.budgetBits; omega,?_⟩
  rw [(zero_one_parameters g).2.2.2.2]
  change g.n*(g.n-1)/2+1≤WeightedTours.pairs target*target.weightBits+target.budgetBits
  change g.n*(g.n-1)/2≤WeightedTours.pairs target at pairs
  omega

theorem payload_comparison (g : SymmetricGraphs.Instance) :
    WeightedTours.payload (output true g)≤WeightedTours.payload (output false g) := by
  exact (unsigned_format_optimum g (output false g) id (fun _ _ same => same)).2.2.2.2

theorem payload_strict (g : SymmetricGraphs.Instance) (large : 3≤g.n) :
    WeightedTours.payload (output true g)<WeightedTours.payload (output false g) := by
  have positive := BinaryWidths.positive g.n
  have product : 6≤g.n*(g.n-1) := Nat.mul_le_mul large (show 2≤g.n-1 by omega)
  rw [(zero_one_parameters g).2.2.2.2,(metric_parameters g).2.2.2.2]
  omega

theorem positive_cost_width (bad bits : Nat) (distinctPositive : 2≤bad) (capacity : bad<2^bits) : 2≤bits := by
  by_cases enough : 2≤bits
  · exact enough
  · have power : 2^bits≤2 := by
      have bound := Nat.pow_le_pow_right (by decide : 1≤2) (show bits≤1 by omega)
      simpa only [Nat.pow_one] using bound
    omega

theorem positive_format_optimum (g : SymmetricGraphs.Instance) (target : WeightedTours.Instance)
    (retain : Fin g.n → Fin target.n) (injective : ∀ a b, retain a=retain b → a=b)
    (bad : Nat) (distinctPositive : 2≤bad) (capacity : bad<2^target.weightBits)
    (positiveTourBudget : target.n≤target.budget) :
    (output false g).n≤target.n ∧ WeightedTours.pairs (output false g)≤WeightedTours.pairs target ∧
      (output false g).weightBits≤target.weightBits ∧ (output false g).budgetBits≤target.budgetBits ∧
      WeightedTours.payload (output false g)≤WeightedTours.payload target := by
  have vertices := FiniteGraphCounts.retained_vertices retain injective
  have pairs := pairs_monotone g.n target.n vertices
  have weightWidth := positive_cost_width bad target.weightBits distinctPositive capacity
  have budgetWidth := BinaryWidths.minimum g.n target.budgetBits target.budgetBitsPositive
    (Nat.lt_of_le_of_lt (Nat.le_trans vertices positiveTourBudget) target.budgetFits)
  have payload : g.n*(g.n-1)/2*2≤WeightedTours.pairs target*target.weightBits :=
    Nat.mul_le_mul pairs weightWidth
  refine ⟨vertices,pairs,weightWidth,budgetWidth,?_⟩
  rw [(metric_parameters g).2.2.2.2]
  change g.n*(g.n-1)/2*2+BinaryWidths.width g.n≤WeightedTours.pairs target*target.weightBits+target.budgetBits
  omega

def cycle4 : SymmetricGraphs.Instance where
  n := 4
  adjacent u v := next u == v || next v == u
  symmetric _ _ := by simp only [Bool.or_comm]

theorem zero_one_nonmetric :
    (output true cycle4).weight (0 : Fin 4) (2 : Fin 4)>
      (output true cycle4).weight (0 : Fin 4) (1 : Fin 4)+(output true cycle4).weight (1 : Fin 4) (2 : Fin 4) := by decide

theorem count_eq (zeroOne : Bool) (g : SymmetricGraphs.Instance)
    [BEq (Solutions WeightedTours.problem (output zeroOne g))]
    [LawfulBEq (Solutions WeightedTours.problem (output zeroOne g))]
    (source : Enumeration (Solutions SymmetricGraphs.problem g))
    (target : Enumeration (Solutions WeightedTours.problem (output zeroOne g))) :
    source.values.length=target.values.length := by
  let e : WitnessEquiv (Solutions SymmetricGraphs.problem g) (Solutions WeightedTours.problem (output zeroOne g)) :=
    (reduction zeroOne).witnesses g
  exact witness_count_eq e source target

end NPFormal.HamiltonianCosts
