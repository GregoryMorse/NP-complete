import NPFormal.Hamiltonian.PathCycleSelector
import NPFormal.DirectedSplit
import NPFormal.SymmetricGraphs

set_option autoImplicit false

namespace NPFormal.NativePathPrefix

open PathCycleSemantics

abbrev Input := HamiltonianVariants.Instance
abbrev Source (g : Input) := Solutions selectedProblem g

def cycle (compact : Bool) (g : Input) : HamiltonianEncoding.Instance :=
  if compact then selectedOutput g else output g.graph

def witnesses (compact : Bool) (g : Input) :
    WitnessEquiv (Source g) (Solutions HamiltonianEncoding.problem (cycle compact g)) := by
  cases compact
  · exact reduction.witnesses g.graph
  · exact selectedReduction.witnesses g

theorem orientation (compact : Bool) (g : Input) :
    (cycle compact g).directed = g.graph.directed := by
  cases compact
  · exact (parameters g.graph g.symmetric).1
  · exact (selected_parameters g).1

theorem order (compact : Bool) (g : Input) :
    (cycle compact g).n =
      if minimumOrder g.graph.directed ≤ g.graph.n+1 then g.graph.n+1 else minimumOrder g.graph.directed := by
  cases compact
  · exact (parameters g.graph g.symmetric).2.1
  · exact (selected_parameters g).2.1

def directed (compact : Bool) (g : Input) : DirectedSplit.Instance :=
  ⟨(cycle compact g).n,(cycle compact g).adjacent⟩

theorem directed_graph (compact : Bool) (g : Input) (flag : g.graph.directed = true) :
    DirectedSplit.sourceGraph (directed compact g) = cycle compact g := by
  have same := (orientation compact g).trans flag
  unfold directed
  cases shape : cycle compact g with
  | mk n d a =>
    rw [shape] at same
    change d = true at same
    subst d
    rfl

def directedWitnesses (compact : Bool) (g : Input) (flag : g.graph.directed = true) :
    WitnessEquiv (Source g) (Solutions DirectedSplit.problem (directed compact g)) := by
  change WitnessEquiv (Source g)
    (Solutions HamiltonianEncoding.problem (DirectedSplit.sourceGraph (directed compact g)))
  rw [directed_graph compact g flag]
  exact witnesses compact g

theorem directed_live (compact : Bool) (g : Input) (flag : g.graph.directed = true) :
    2 ≤ (directed compact g).n := by
  change 2 ≤ (cycle compact g).n
  rw [order,minimumOrder,flag]
  simp only [ite_true]
  split <;> omega

private theorem constant_symmetric (u v : Fin (constant false).n) :
    (constant false).adjacent u v = (constant false).adjacent v u := by
  change (u != v) = (v != u)
  by_cases equal : u = v
  · simp [equal]
  · rw [bne_iff_ne.mpr equal,bne_iff_ne.mpr (Ne.symm equal)]

theorem cycle_symmetric (compact : Bool) (g : Input) (flag : g.graph.directed = false) :
    ∀ u v, (cycle compact g).adjacent u v = (cycle compact g).adjacent v u := by
  have same := g.symmetric flag
  by_cases live : minimumOrder g.graph.directed ≤ g.graph.n+1
  · cases compact
    · change ∀ u v, (output g.graph).adjacent u v = (output g.graph).adjacent v u
      rw [output,ite_eq_left live]
      exact symmetric_universal g.graph.adjacent same
    · change ∀ u v, (selectedOutput g).adjacent u v = (selectedOutput g).adjacent v u
      rw [selectedOutput,ite_eq_left live]
      simp only [selectedMasks,flag,withAttachments]
      exact symmetric_masked g.graph.adjacent same _
  · cases compact
    · change ∀ u v, (output g.graph).adjacent u v = (output g.graph).adjacent v u
      rw [output,ite_eq_right live,flag]
      exact constant_symmetric
    · change ∀ u v, (selectedOutput g).adjacent u v = (selectedOutput g).adjacent v u
      rw [selectedOutput,ite_eq_right live,flag]
      exact constant_symmetric

def undirected (compact : Bool) (g : Input) (flag : g.graph.directed = false) : SymmetricGraphs.Instance :=
  ⟨(cycle compact g).n,(cycle compact g).adjacent,cycle_symmetric compact g flag⟩

theorem undirected_graph (compact : Bool) (g : Input) (flag : g.graph.directed = false) :
    SymmetricGraphs.graph (undirected compact g flag) = cycle compact g := by
  have normalize (h : HamiltonianEncoding.Instance) (same : h.directed = false) :
      (⟨h.n,false,h.adjacent⟩ : HamiltonianEncoding.Instance) = h := by
    cases h with
    | mk n d a =>
      change d = false at same
      subst d
      rfl
  exact normalize (cycle compact g) ((orientation compact g).trans flag)

def undirectedWitnesses (compact : Bool) (g : Input) (flag : g.graph.directed = false) :
    WitnessEquiv (Source g) (Solutions SymmetricGraphs.problem (undirected compact g flag)) := by
  change WitnessEquiv (Source g)
    (Solutions HamiltonianEncoding.problem (SymmetricGraphs.graph (undirected compact g flag)))
  rw [undirected_graph compact g flag]
  exact witnesses compact g

/-- An exact suffix cannot turn the subset of paths admitted by an attachment
mask into a strict count expansion. -/
theorem mask_factor_after_suffix (g : HamiltonianEncoding.Instance)
    (outgoing incoming : Fin g.n → Bool) (live : minimumOrder g.directed ≤ g.n+1)
    {A : Type}
    (suffix : WitnessEquiv (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming)) A)
    (source : Enumeration (Solutions problem g)) (target : Enumeration A)
    (q : Nat) (positive : 0 < source.values.length) (nonzero : 0 < q)
    (factor : target.values.length = source.values.length*q) : q = 1 := by
  classical
  let B := Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming)
  letI : BEq B := ⟨fun a b => decide (a = b)⟩
  letI : LawfulBEq B := {eq_of_beq := of_decide_eq_true, rfl := of_decide_eq_self_eq_true _}
  let middle := target.map suffix.symm
  have count : middle.values.length = target.values.length := by
    simp only [middle,Enumeration.map,List.length_map]
  exact strict_factor_excluded g outgoing incoming live source middle positive q nonzero (count.trans factor)

end NPFormal.NativePathPrefix
