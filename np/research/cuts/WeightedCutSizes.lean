import SatCutCompiler
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WeightedCutExpansion
open CutPathPlan

def directCount {n : Nat} (e : SignedCut.Edge n) : Nat := if e.amount=1 then 1 else 0

def cloneCount (p : SignedCut.Instance) : Nat := count p.edges positiveClones+negatives p

def innerCount (p : SignedCut.Instance) : Nat := count p.edges positiveClones+2*negatives p

theorem job_counts {n : Nat} (paths : Nat) (e : SignedCut.Edge n) :
    ((jobsFor e).map (jobVertices paths)).sum =
      positiveClones e+negativeClones e+paths*(positiveClones e+2*negativeClones e) ∧
    ((jobsFor e).map (jobEdges paths)).sum =
      directCount e+positiveClones e+negativeClones e+paths*(2*positiveClones e+3*negativeClones e) := by
  by_cases same : e.amount=1
  · simp [jobsFor,same,jobVertices,jobEdges,directCount,positiveClones,negativeClones]
  · by_cases negative : e.amount<0
    · simp [jobsFor,same,negative,jobVertices,jobEdges,directCount,positiveClones,negativeClones,
        show ¬1<e.amount by omega,HardPathGraph.insideWidth,HardPathCuts.length,
        List.map_replicate,List.sum_replicate_nat,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    · by_cases zero : e.amount=0
      · simp [jobsFor,zero,jobVertices,jobEdges,directCount,positiveClones,negativeClones]
      · have positive : 1<e.amount := by omega
        simp [jobsFor,same,positive,negative,jobVertices,jobEdges,directCount,positiveClones,negativeClones,
          HardPathGraph.insideWidth,HardPathCuts.length,List.map_replicate,List.sum_replicate_nat,
          Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem grouped_counts (p : SignedCut.Instance) (paths : Nat) :
    ((jobs p).map (jobVertices paths)).sum=cloneCount p+paths*innerCount p ∧
      ((jobs p).map (jobEdges paths)).sum=count p.edges directCount+cloneCount p+hard p paths := by
  have counts (es : List (SignedCut.Edge p.n)) :
      ((es.flatMap jobsFor).map (jobVertices paths)).sum =
        count es positiveClones+count es negativeClones+paths*(count es positiveClones+2*count es negativeClones) ∧
      ((es.flatMap jobsFor).map (jobEdges paths)).sum =
        count es directCount+count es positiveClones+count es negativeClones+
          paths*(2*count es positiveClones+3*count es negativeClones) := by
    induction es with
    | nil => simp [count]
    | cons e rest ih =>
      have row := job_counts paths e
      simp only [List.flatMap_cons,List.map_append,List.sum_append,row.1,row.2,ih.1,ih.2,
        count,List.map_cons,List.sum_cons,Nat.mul_add]
      constructor <;> ac_rfl
  simpa [jobs,cloneCount,innerCount,hard,negatives,Nat.add_assoc] using counts p.edges

theorem output_sizes (p : SignedCut.Instance) (paths : Nat) (proof : 2≤paths) :
    (output p paths proof).n=p.n+cloneCount p+paths*innerCount p ∧
    (output p paths proof).edges.length=count p.edges directCount+cloneCount p+hard p paths ∧
    (output p paths proof).threshold=p.threshold+(negatives p : Int)+(hard p paths : Int) := by
  have size := build_dimensions paths proof (start p.n) (jobs p)
  have shape := (List.mergeSort_perm (plan p paths proof).edges earlier).length_eq
  have counts := grouped_counts p paths
  change (plan p paths proof).dim=_ ∧ ((plan p paths proof).edges.mergeSort earlier).length=_ ∧ _
  rw [shape]
  exact ⟨by simpa [plan,start,counts.1,Nat.add_assoc] using size.1,
    by simpa [plan,start,counts.2] using size.2,rfl⟩

theorem compact_dominates (p : SignedCut.Instance) (paths : Nat) (proof : 2≤paths) :
    (output p 2 (Nat.le_refl _)).n≤(output p paths proof).n ∧
    (output p 2 (Nat.le_refl _)).edges.length≤(output p paths proof).edges.length := by
  have compact := output_sizes p 2 (Nat.le_refl _)
  have ordinary := output_sizes p paths proof
  constructor
  · rw [compact.1,ordinary.1]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (innerCount p) proof) _
  · rw [compact.2.1,ordinary.2.1]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ proof) _

theorem compact_strict (p : SignedCut.Instance) (paths : Nat) (large : 2<paths) (clones : 0<cloneCount p) :
    (output p 2 (Nat.le_refl _)).n<(output p paths (Nat.le_of_lt large)).n ∧
    (output p 2 (Nat.le_refl _)).edges.length<(output p paths (Nat.le_of_lt large)).edges.length := by
  have compact := output_sizes p 2 (Nat.le_refl _)
  have ordinary := output_sizes p paths (Nat.le_of_lt large)
  have inside : 0<innerCount p := by unfold innerCount; unfold cloneCount at clones; omega
  have hardEdge : 0<2*count p.edges positiveClones+3*count p.edges negativeClones := by
    unfold cloneCount negatives at clones
    omega
  constructor
  · rw [compact.1,ordinary.1]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right large inside) _
  · rw [compact.2.1,ordinary.2.1]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right large hardEdge) _

end NPFormal.WeightedCutExpansion
