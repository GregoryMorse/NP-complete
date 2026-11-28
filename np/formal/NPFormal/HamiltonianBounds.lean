import NPFormal.HamiltonianEncoding
import NPFormal.FinitePairCounts
import NPFormal.ClauseCosts
set_option linter.unusedSimpArgs false

namespace NPFormal.HamiltonianBounds
open GadgetSubstitution PermutationMatrix HamiltonianMatrix HamiltonianEncoding FinitePairCounts

theorem descending_sum (n : Nat) : (descending n).length=PrivateBlocks.sum n (between n) := by
  simp only [descending,List.length_flatMap,List.length_map]
  exact PrivateLayout.finRange_sum n _

theorem descending_succ (n : Nat) : (descending (n+1)).length=(descending n).length+(n-1) := by
  rw [descending_sum,PrivateBlocks.sum,between_last]
  have cast : (fun i : Fin n => between (n+1) i.castSucc)=between n := funext (between_castSucc n)
  rw [cast,← descending_sum]
  exact Nat.add_comm _ _

theorem descending_length (n : Nat) : (descending n).length=(n-1)*(n-2)/2 := by
  have equal : ∀ n, (descending n).length=(pairs (n-1)).length := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [descending_succ,ih]
      cases n with
      | zero => rfl
      | succ k => simp only [Nat.succ_sub_one,pairs_succ]
  rw [equal,pairs_length]
  have sub : n-1-1=n-2 := by omega
  rw [sub]

theorem two_cost {V : Type} (weight : Nat → Nat) (n : Nat) (left right : Fin n → V) :
    ClauseCosts.cost weight (twoRows n left right)=
      weight n+weight n+(pairs n).length*(weight 2+weight 2) := by
  rw [twoRows,ClauseCosts.append,ClauseCosts.flatMap]
  simp only [ClauseCosts.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_map,List.length_finRange,List.length_cons,List.length_nil,Nat.add_zero,
    List.map_const',List.sum_replicate_nat]

theorem interleaved_cost (weight : Nat → Nat) (n : Nat) :
    ClauseCosts.cost weight (interleaved n)=
      n*(weight n+weight n+(pairs n).length*(weight 2+weight 2)) := by
  rw [interleaved,ClauseCosts.flatMap]
  simp only [two_cost,List.map_const',List.sum_replicate_nat,List.length_finRange]

theorem adjacency_cost {n : Nat} (weight : Nat → Nat) (adjacent : Fin n → Fin n → Bool) :
    ClauseCosts.cost weight (adjacencyRows adjacent)=(forbidden adjacent).length*(n*weight 2) := by
  rw [adjacencyRows,ClauseCosts.flatMap]
  simp only [ClauseCosts.cost,List.map_map,Function.comp_def,List.length_cons,List.length_nil,
    List.map_const',List.sum_replicate_nat,List.length_finRange]

theorem root_cost (weight : Nat → Nat) (n : Nat) (large : 2≤n) :
    ClauseCosts.cost weight (rootRows n large)=weight 1 := by rfl

theorem orientation_cost (weight : Nat → Nat) (n : Nat) (large : 2≤n) :
    ClauseCosts.cost weight (orientationRows n large)=(descending n).length*weight 2 := by
  simp only [orientationRows,ClauseCosts.cost,List.map_map,Function.comp_def,
    List.length_cons,List.length_nil,List.map_const',List.sum_replicate_nat]

theorem rows_cost {n : Nat} (weight : Nat → Nat) (adjacent : Fin n → Fin n → Bool)
    (directed : Bool) (large : (if directed then 2 else 3)≤n) :
    ClauseCosts.cost weight (HamiltonianMatrix.rows adjacent directed large)=
      n*(weight n+weight n+(pairs n).length*(weight 2+weight 2))+
        (forbidden adjacent).length*(n*weight 2)+weight 1+
          (if directed then 0 else (descending n).length*weight 2) := by
  unfold HamiltonianMatrix.rows
  simp only [ClauseCosts.append,interleaved_cost,adjacency_cost,root_cost]
  cases directed with
  | false =>
    exact congrArg (fun x => n*(weight n+weight n+(pairs n).length*(weight 2+weight 2))+
      (forbidden adjacent).length*(n*weight 2)+weight 1+x)
        (orientation_cost weight n (by simp only [Bool.false_eq_true,ite_false] at large; omega))
  | true => rfl

def arcs {n : Nat} (adjacent : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u =>
    ((List.finRange n).filter (fun v => u != v && adjacent u v)).map (fun v => (u,v)))

theorem row_partition {n : Nat} (adjacent : Fin n → Fin n → Bool) (u : Fin n) :
    ((List.finRange n).filter (fun v => u != v && !(adjacent u v))).length+
      ((List.finRange n).filter (fun v => u != v && adjacent u v)).length=n-1 := by
  have partition := List.length_eq_countP_add_countP (fun v => adjacent u v)
    (l:=(List.finRange n).filter (fun v => u != v))
  simp only [List.countP_eq_length_filter,List.filter_filter] at partition
  have predicate : (fun v : Fin n => decide (¬adjacent u v=true) && (u != v))=
      (fun v => (u != v) && !(adjacent u v)) := by
    funext v
    cases adjacent u v <;> simp
  have positive : (fun v : Fin n => adjacent u v && (u != v))=
      (fun v => (u != v) && adjacent u v) := funext (fun _ => Bool.and_comm _ _)
  rw [positive,predicate,filter_ne_length] at partition
  omega

theorem forbidden_arcs {n : Nat} (adjacent : Fin n → Fin n → Bool) :
    (forbidden adjacent).length+(arcs adjacent).length=n*(n-1) := by
  simp only [forbidden,arcs,List.length_flatMap,List.length_map,PrivateLayout.finRange_sum]
  rw [← sum_add]
  have constant : (fun u : Fin n =>
      ((List.finRange n).filter (fun v => u != v && !(adjacent u v))).length+
      ((List.finRange n).filter (fun v => u != v && adjacent u v)).length)=(fun _ => n-1) :=
    funext (row_partition adjacent)
  rw [constant,PrivateBlocks.sum_constant]

theorem forbidden_length {n : Nat} (adjacent : Fin n → Fin n → Bool) :
    (forbidden adjacent).length=n*(n-1)-(arcs adjacent).length := by
  have h := forbidden_arcs adjacent
  omega

def orientationCount (n : Nat) (directed : Bool) : Nat :=
  if directed then 0 else (n-1)*(n-2)/2

theorem largeOutput_cost (g : Instance) (large : (if g.directed then 2 else 3)≤g.n)
    (weight : Nat → Nat) :
    ((PalomarBridge.formula (largeOutput g large)).map (fun row => weight row.length)).sum=
      ClauseCosts.cost weight (HamiltonianMatrix.rows g.adjacent g.directed large) := by
  simp only [PalomarBridge.formula,largeOutput,FiniteCNF.formula,FiniteCNF.reindex,
    GadgetSubstitution.substitute,ClauseCosts.cost,List.map_map,Function.comp_def,List.length_map]

theorem large_parameters (g : Instance) (large : (if g.directed then 2 else 3)≤g.n) :
    (largeOutput g large).n=g.n*g.n ∧
    (largeOutput g large).clauses.length=
      g.n*(2+(g.n*(g.n-1)/2)*2)+(forbidden g.adjacent).length*g.n+1+orientationCount g.n g.directed ∧
    FlatCompiler.literals (PalomarBridge.formula (largeOutput g large))=
      g.n*(g.n+g.n+(g.n*(g.n-1)/2)*4)+
        (forbidden g.adjacent).length*(g.n*2)+1+orientationCount g.n g.directed*2 := by
  have clauses := largeOutput_cost g large (fun _ => 1)
  have slots := largeOutput_cost g large id
  rw [rows_cost,pairs_length] at clauses slots
  simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one,PalomarBridge.formula,
    List.length_map] at clauses
  change FlatCompiler.literals (PalomarBridge.formula (largeOutput g large))=_ at slots
  simp only [id_eq] at slots
  refine ⟨rfl,?_,?_⟩
  · simpa only [descending_length,orientationCount] using clauses
  · cases flag : g.directed <;>
      simpa only [flag,Bool.false_eq_true,ite_true,ite_false,descending_length,orientationCount,
        Nat.zero_mul] using slots

theorem prefix_helpers (g : Instance) (large : (if g.directed then 2 else 3)≤g.n) :
    FlatCompiler.auxiliaries (PalomarBridge.formula (largeOutput g large))=2*g.n*(g.n-3) := by
  have helpers := largeOutput_cost g large (fun k => k-3)
  change FlatCompiler.auxiliaries (PalomarBridge.formula (largeOutput g large))=_ at helpers
  rw [rows_cost] at helpers
  simp only [Nat.sub_self,Nat.reduceSub,Nat.mul_zero,Nat.zero_add,Nat.add_zero,ite_self] at helpers
  rw [helpers]
  simp [Nat.mul_add,Nat.add_mul,Nat.two_mul]

theorem rows_width {n : Nat} (adjacent : Fin n → Fin n → Bool) (directed : Bool)
    (large : (if directed then 2 else 3)≤n) :
    ∀ row ∈ HamiltonianMatrix.rows adjacent directed large, row.length≤n := by
  have small : 2≤n := by cases directed <;> simp_all <;> omega
  have zeroCost := rows_cost (fun k => if k≤n then 0 else 1) adjacent directed large
  have one : 1≤n := by omega
  simp only [ite_eq_left_of_eq_true,decide_true,ite_true,Nat.le_refl,small,one,Nat.mul_zero,
    Nat.zero_add,Nat.add_zero,ite_self] at zeroCost
  have each := (ClauseCosts.zero_iff _ _).mp zeroCost
  intro row member
  have h := each row member
  split at h <;> omega

/-- General destination formulas for the inlined exact prefix version. The
    small-graph shortcut remains the explicit zero-variable false CNF. -/
theorem three_parameters (g : Instance) (large : (if g.directed then 2 else 3)≤g.n) :
    let base := largeOutput g large
    let excess := 2*g.n*(g.n-3)
    (FlatCompiler.output base).1=g.n*g.n+excess ∧
    (FlatCompiler.output base).2.length=base.clauses.length+3*excess ∧
    FlatCompiler.literals (FlatCompiler.output base).2=
      FlatCompiler.literals (PalomarBridge.formula base)+6*excess ∧
    (∀ row ∈ (FlatCompiler.output base).2, row.length≤3) ∧
      FlatCompiler.Below (FlatCompiler.output base).1 (FlatCompiler.output base).2 := by
  have parameters := FlatCompiler.output_parameters (largeOutput g large)
  dsimp only at parameters ⊢
  rw [prefix_helpers] at parameters
  simpa only [(large_parameters g large).1,PalomarBridge.formula,List.length_map] using parameters

end NPFormal.HamiltonianBounds
