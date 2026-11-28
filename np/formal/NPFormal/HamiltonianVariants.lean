import NPFormal.TraversalSymmetry
import NPFormal.HamiltonianBounds
set_option linter.unusedSimpArgs false

namespace NPFormal.HamiltonianVariants
open GadgetSubstitution PermutationMatrix TraversalSymmetry

def Valid {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool) (root : Bool) (p : Permutation n) : Prop :=
  if root then HamiltonianMatrix.Rooted large p.val ∧ HamiltonianMatrix.Traversal adjacent p.val
  else HamiltonianMatrix.Traversal adjacent p.val

def rows {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool) (root : Bool) : Formula (Fin n × Fin n) :=
  interleaved n ++ HamiltonianMatrix.adjacencyRows adjacent ++
    if root then HamiltonianMatrix.rootRows n large else []

theorem rows_matrix {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool) (root : Bool) (p : Permutation n) :
    evaluate .cnf (rows large adjacent root) (fun q => matrix p.val q.1 q.2)=true ↔ Valid large adjacent root p := by
  have pieces : evaluate .cnf (rows large adjacent root) (fun q => matrix p.val q.1 q.2)=true ↔
      (evaluate .cnf (interleaved n) (fun q => matrix p.val q.1 q.2)=true ∧
        evaluate .cnf (HamiltonianMatrix.adjacencyRows adjacent) (fun q => matrix p.val q.1 q.2)=true) ∧
      evaluate .cnf (if root then HamiltonianMatrix.rootRows n large else []) (fun q => matrix p.val q.1 q.2)=true := by
    simp only [rows,evaluate,List.all_append,Bool.and_eq_true]
  have good := matrix_valid p.val p.property
  rw [pieces,interleaved_semantics,HamiltonianMatrix.adjacency_matrix large]
  simp only [good,true_and]
  cases root with
  | false => simp [Valid,evaluate]
  | true =>
    simp only [ite_true,HamiltonianMatrix.root_matrix,Valid]
    exact And.comm

theorem rows_valid {n : Nat} (large : 2≤n) (adjacent : Fin n → Fin n → Bool) (root : Bool)
    (a : Fin n → Fin n → Bool) (valid : evaluate .cnf (rows large adjacent root) (fun p => a p.1 p.2)=true) :
    MatrixValid n a := by
  simp only [rows,evaluate,List.all_append,Bool.and_eq_true] at valid
  exact (interleaved_semantics n a).mp valid.1.1

def largeFactor (n : Nat) (directed root : Bool) : Nat :=
  if directed then (if root then 1 else n) else (if root then 2 else 2*n)

theorem largeFactor_positive (n : Nat) (directed root : Bool) (large : 2≤n) : 0<largeFactor n directed root := by
  unfold largeFactor
  split <;> split <;> omega

def countedTraversals {n : Nat} (adjacent : Fin n → Fin n → Bool) (directed root : Bool)
    (large : (if directed then 2 else 3)≤n)
    (symmetric : directed=false → ∀ u v, adjacent u v=adjacent v u) :
    WitnessEquiv {p : Permutation n // Valid (by cases directed <;> simp_all <;> omega) adjacent root p}
      ({p : Permutation n // HamiltonianMatrix.Valid adjacent directed large p} × Fin (largeFactor n directed root)) := by
  cases directed with
  | true =>
    cases root with
    | true => exact (directedWitnesses large adjacent).symm.trans (unitProduct _).symm
    | false => exact (rotation large adjacent).trans ((directedWitnesses large adjacent).symm.product (WitnessEquiv.refl _))
  | false =>
    cases root with
    | true =>
      exact (reversalTags large adjacent (symmetric rfl)).trans
        ((canonicalWitnesses large adjacent).symm.product (WitnessEquiv.refl _))
    | false =>
      exact (dihedral large adjacent (symmetric rfl)).trans
        ((canonicalWitnesses large adjacent).symm.product (WitnessEquiv.refl _))

structure Instance where
  graph : HamiltonianEncoding.Instance
  symmetric : graph.directed=false → ∀ u v, graph.adjacent u v=graph.adjacent v u

def problem : Problem where
  Instance := Instance
  Witness g := Permutation g.graph.n
  valid g p := HamiltonianEncoding.accepts g.graph p

def largeOutput (root : Bool) (g : Instance) (large : (if g.graph.directed then 2 else 3)≤g.graph.n) : NPFormal.CNF :=
  FiniteCNF.formula (g.graph.n*g.graph.n)
    (FiniteCNF.reindex (HamiltonianEncoding.coordinate g.graph large)
      (rows (by
        have h : 2≤(if g.graph.directed then 2 else 3) := by split <;> decide
        omega) g.graph.adjacent root))

def output (root : Bool) (g : Instance) : NPFormal.CNF :=
  if large : (if g.graph.directed then 2 else 3)≤g.graph.n then largeOutput root g large else ⟨0,[[]]⟩

def factor (root : Bool) (g : Instance) : Nat :=
  if (if g.graph.directed then 2 else 3)≤g.graph.n then largeFactor g.graph.n g.graph.directed root else 1

def largeWitnesses (root : Bool) (g : Instance) (large : (if g.graph.directed then 2 else 3)≤g.graph.n) :
    WitnessEquiv (Solutions satProblem (largeOutput root g large))
      (Solutions problem g × Fin (largeFactor g.graph.n g.graph.directed root)) := by
  have lower : 2≤(if g.graph.directed then 2 else 3) := by split <;> decide
  have small : 2≤g.graph.n := by omega
  let matrix := constrainedWitnesses g.graph.n (rows small g.graph.adjacent root) (Valid small g.graph.adjacent root)
    (rows_valid small g.graph.adjacent root) (rows_matrix small g.graph.adjacent root)
  let flat := matrix.trans (FiniteCNF.matrixToSAT g.graph.n (by omega) (rows small g.graph.adjacent root))
  exact (flat.symm.trans (countedTraversals g.graph.adjacent g.graph.directed root large g.symmetric)).trans
    ((HamiltonianEncoding.sourceWitnesses g.graph large).symm.product (WitnessEquiv.refl _))

def reduction (root : Bool) : UniformReduction problem satProblem where
  map := output root
  factor := factor root
  positive g := by
    change 0<HamiltonianVariants.factor root g
    by_cases large : (if g.graph.directed then 2 else 3)≤g.graph.n
    · have small : 2≤g.graph.n := by
        have lower : 2≤(if g.graph.directed then 2 else 3) := by split <;> decide
        omega
      simpa only [HamiltonianVariants.factor,ite_eq_left large] using
        largeFactor_positive g.graph.n g.graph.directed root small
    · simp only [HamiltonianVariants.factor,ite_eq_right large]
      decide
  witnesses g := by
    by_cases large : (if g.graph.directed then 2 else 3)≤g.graph.n
    · simpa only [output,dite_eq_left large,factor,ite_eq_left large] using largeWitnesses root g large
    · have same : output root g=(⟨0,[[]]⟩ : NPFormal.CNF) := by simp only [output,dite_eq_right large]
      rw [same]
      exact {
        encode w := (HamiltonianEncoding.false_target w).elim
        decode w := (HamiltonianEncoding.small_source g.graph large w.1).elim
        decode_encode w := (HamiltonianEncoding.false_target w).elim
        encode_decode w := (HamiltonianEncoding.small_source g.graph large w.1).elim }

def threeReduction (root : Bool) : UniformReduction problem FlatCompiler.flatProblem :=
  (reduction root).trans FlatCompiler.reduction.toUniform

theorem three_factor (root : Bool) (g : Instance) : (threeReduction root).factor g=factor root g := by
  simp only [threeReduction,UniformReduction.trans,ParsimoniousReduction.toUniform,reduction,Nat.mul_one]

theorem rows_cost {n : Nat} (weight : Nat → Nat) (large : 2≤n)
    (adjacent : Fin n → Fin n → Bool) (root : Bool) :
    ClauseCosts.cost weight (rows large adjacent root)=
      n*(weight n+weight n+(pairs n).length*(weight 2+weight 2))+
        (HamiltonianMatrix.forbidden adjacent).length*(n*weight 2)+(if root then weight 1 else 0) := by
  unfold rows
  simp only [ClauseCosts.append,HamiltonianBounds.interleaved_cost,HamiltonianBounds.adjacency_cost]
  cases root
  · rfl
  · exact congrArg (fun x => n*(weight n+weight n+(pairs n).length*(weight 2+weight 2))+
      (HamiltonianMatrix.forbidden adjacent).length*(n*weight 2)+x) (HamiltonianBounds.root_cost weight n large)

theorem largeOutput_cost (root : Bool) (g : Instance) (large : (if g.graph.directed then 2 else 3)≤g.graph.n)
    (weight : Nat → Nat) :
    ((PalomarBridge.formula (largeOutput root g large)).map (fun row => weight row.length)).sum=
      ClauseCosts.cost weight (rows (by
        have h : 2≤(if g.graph.directed then 2 else 3) := by split <;> decide
        omega) g.graph.adjacent root) := by
  simp only [PalomarBridge.formula,largeOutput,FiniteCNF.formula,FiniteCNF.reindex,
    GadgetSubstitution.substitute,ClauseCosts.cost,List.map_map,Function.comp_def,List.length_map]

theorem large_parameters (root : Bool) (g : Instance) (large : (if g.graph.directed then 2 else 3)≤g.graph.n) :
    (largeOutput root g large).n=g.graph.n*g.graph.n ∧
    (largeOutput root g large).clauses.length=
      g.graph.n*(2+(g.graph.n*(g.graph.n-1)/2)*2)+(HamiltonianMatrix.forbidden g.graph.adjacent).length*g.graph.n+
        (if root then 1 else 0) ∧
    FlatCompiler.literals (PalomarBridge.formula (largeOutput root g large))=
      g.graph.n*(g.graph.n+g.graph.n+(g.graph.n*(g.graph.n-1)/2)*4)+
        (HamiltonianMatrix.forbidden g.graph.adjacent).length*(g.graph.n*2)+(if root then 1 else 0) := by
  have clauses := largeOutput_cost root g large (fun _ => 1)
  have slots := largeOutput_cost root g large id
  rw [rows_cost,FinitePairCounts.pairs_length] at clauses slots
  simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one,PalomarBridge.formula,List.length_map] at clauses
  change FlatCompiler.literals (PalomarBridge.formula (largeOutput root g large))=_ at slots
  exact ⟨rfl,clauses,slots⟩

theorem prefix_helpers (root : Bool) (g : Instance) (large : (if g.graph.directed then 2 else 3)≤g.graph.n) :
    FlatCompiler.auxiliaries (PalomarBridge.formula (largeOutput root g large))=2*g.graph.n*(g.graph.n-3) := by
  have helpers := largeOutput_cost root g large (fun k => k-3)
  change FlatCompiler.auxiliaries (PalomarBridge.formula (largeOutput root g large))=_ at helpers
  rw [rows_cost] at helpers
  simp only [Nat.reduceSub,Nat.mul_zero,Nat.zero_add,Nat.add_zero,ite_self] at helpers
  rw [helpers]
  simp [Nat.mul_add,Nat.add_mul,Nat.two_mul]

theorem three_parameters (root : Bool) (g : Instance) (large : (if g.graph.directed then 2 else 3)≤g.graph.n) :
    let base := largeOutput root g large
    let excess := 2*g.graph.n*(g.graph.n-3)
    (FlatCompiler.output base).1=g.graph.n*g.graph.n+excess ∧
    (FlatCompiler.output base).2.length=base.clauses.length+3*excess ∧
    FlatCompiler.literals (FlatCompiler.output base).2=
      FlatCompiler.literals (PalomarBridge.formula base)+6*excess ∧
    (∀ row ∈ (FlatCompiler.output base).2, row.length≤3) ∧
      FlatCompiler.Below (FlatCompiler.output base).1 (FlatCompiler.output base).2 := by
  have parameters := FlatCompiler.output_parameters (largeOutput root g large)
  dsimp only at parameters ⊢
  rw [prefix_helpers] at parameters
  simpa only [(large_parameters root g large).1,PalomarBridge.formula,List.length_map] using parameters

theorem recover_count (root : Bool) (g : Instance) [BEq (Solutions problem g)] [LawfulBEq (Solutions problem g)]
    (source : Enumeration (Solutions problem g)) (target : Enumeration (Solutions satProblem (output root g))) :
    target.values.length/factor root g=source.values.length := by
  let e : WitnessEquiv (Solutions satProblem (output root g)) (Solutions problem g × Fin (factor root g)) :=
    (reduction root).witnesses g
  exact uniform_count_recover e ((reduction root).positive g) source target

end NPFormal.HamiltonianVariants
