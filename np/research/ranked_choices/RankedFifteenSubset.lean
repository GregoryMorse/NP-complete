import SubsetCountBounds
import BitThresholdRank
import KnapsackDisjoint
import ThreeColorExtension
import RankedFifteenFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RankedFifteenSubset
open VertexSubsets (card independent)
open SubsetDuality (Kind Instance problem valid)
open SubsetCountBounds (truth models equivalent_count)
open RankedFifteenBounds (amount positive)
open GraphComplements (edgeCount)

def pairs : List (Nat × Nat) := [(0,1),(2,3),(2,4)]

abbrev graph (b : Nat) : SymmetricGraphs.Instance where
  n := 5+b
  adjacent u v := pairs.contains (min u.val v.val,max u.val v.val)
  symmetric _ _ := by rw [Nat.min_comm,Nat.max_comm]

abbrev base (b : Nat) : Instance := ⟨graph b,0⟩

theorem small_endpoints {b : Nat} {u v : Fin (5+b)} (h : (graph b).adjacent u v=true) :
    u.val<5 ∧ v.val<5 := by
  have seen : (min u.val v.val,max u.val v.val)∈pairs := List.contains_iff_mem.mp h
  have small : ∀ p : Nat × Nat, p∈pairs → p.2<5 := by simp [pairs]
  have within := small _ seen
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) within,Nat.lt_of_le_of_lt (Nat.le_max_right _ _) within⟩

theorem independent_split (b : Nat) (w : Fin (5+b) → Bool) :
    independent (graph b) w ↔ independent (graph 0) (fun i => w (i.castAdd b)) := by
  constructor
  · intro proper u v ne edge selected
    have diff : u.castAdd b≠v.castAdd b := fun h => ne (Fin.ext (congrArg (fun t : Fin (5+b) => t.val) h))
    exact proper (u.castAdd b) (v.castAdd b) diff edge selected
  · intro proper u v ne edge selected
    obtain ⟨hu,hv⟩ := small_endpoints edge
    let a : Fin 5 := ⟨u.val,hu⟩
    let c : Fin 5 := ⟨v.val,hv⟩
    have aEq : a.castAdd b=u := Fin.ext rfl
    have cEq : c.castAdd b=v := Fin.ext rfl
    have diff : a≠c := fun h => ne (Fin.ext (congrArg (fun t : Fin 5 => t.val) h))
    exact proper a c diff edge (by
      change w (a.castAdd b)=true ∧ w (c.castAdd b)=true
      rw [aEq,cEq]
      exact selected)

theorem valid_base (b : Nat) (w : Fin (5+b) → Bool) :
    valid .independent (base b) w ↔ independent (graph b) w := by
  change (0≤(card w : Int) ∧ independent (graph b) w) ↔ _
  simp

def coreEnum := FiniteModels.filterEnumeration (CanonicalColumns.columns 5) (truth .independent (base 0))

theorem core_count : coreEnum.values.length=15 := by decide +kernel

def coreRank : WitnessEquiv (Fin 15) (Solutions (problem .independent) (base 0)) :=
  (WitnessEquiv.finCast core_count.symm).trans (coreEnum.index.symm.trans
    ((WitnessEquiv.refl _).restrict (fun w => truth .independent (base 0) w=true) (valid .independent (base 0))
      (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩)))

def blocks (b : Nat) : WitnessEquiv (Solutions (problem .independent) (base b))
    (Solutions (problem .independent) (base 0) × (Fin b → Bool)) :=
  ((KnapsackDisjoint.wordSplit 5 b).restrict _ (fun w => valid .independent (base 0) w.1)
    (fun w => (valid_base b w).trans ((independent_split b w).trans (valid_base 0 _).symm))).trans
      (SupportCompression.peel (valid .independent (base 0)))

def independentRank (b : Nat) : WitnessEquiv (Fin (amount b)) (Solutions (problem .independent) (base b)) :=
  (WitnessEquiv.finProduct 15 (2^b) (Nat.two_pow_pos b)).symm.trans
    ((coreRank.product (BitCodes.equivalence b).symm).trans (blocks b).symm)

def baseEdges : List (Fin 5 × Fin 5) := [(0,1),(2,3),(2,4)]

theorem core_members : ∀ u v : Fin 5,
    (u,v)∈baseEdges ↔ u.val<v.val ∧ (graph 0).adjacent u v=true := by decide +kernel

def lifted {b : Nat} (e : Fin 5 × Fin 5) : Fin (5+b) × Fin (5+b) :=
  (e.1.castAdd b,e.2.castAdd b)

theorem graph_edges (b : Nat) : edgeCount (graph b)=3 := by
  have distinct : (baseEdges.map (@lifted b)).Nodup :=
    (by decide : baseEdges.Nodup).map _ (fun a c ne eq => ne (Prod.ext
      (Fin.ext (congrArg (fun e => e.1.val) eq)) (Fin.ext (congrArg (fun e => e.2.val) eq))))
  have perm : (ThreeColorExtension.edges (graph b)).Perm (baseEdges.map (@lifted b)) := by
    apply (List.perm_ext_iff_of_nodup (ThreeColorExtension.edges_unique _) distinct).mpr
    rintro ⟨u,v⟩
    rw [ThreeColorExtension.mem_edges]
    constructor
    · rintro ⟨lt,edge⟩
      obtain ⟨hu,hv⟩ := small_endpoints edge
      exact List.mem_map.mpr ⟨(⟨u.val,hu⟩,⟨v.val,hv⟩),(core_members _ _).mpr ⟨lt,edge⟩,rfl⟩
    · intro seen
      obtain ⟨⟨a,c⟩,member,equal⟩ := List.mem_map.mp seen
      change (a.castAdd b,c.castAdd b)=(u,v) at equal
      rw [← (Prod.mk.inj equal).1,← (Prod.mk.inj equal).2]
      exact (core_members a c).mp member
  change (ThreeColorExtension.edges (graph b)).length=3
  rw [perm.length_eq,List.length_map]
  rfl

def target (kind : Kind) (b : Nat) := SubsetDuality.output .independent kind (base b)

def code (kind : Kind) (b : Nat) : WitnessEquiv (Fin (amount b)) (Solutions (problem kind) (target kind b)) :=
  (independentRank b).trans ((SubsetDuality.reduction .independent kind).witnesses (base b))

theorem target_count (kind : Kind) (b : Nat) : models kind (target kind b)=amount b := by
  simpa only [finEnumeration,List.length_finRange] using
    equivalent_count kind (target kind b) (code kind b).symm (finEnumeration (amount b))

theorem target_inactive (kind : Kind) (b : Nat) : SubsetCountBounds.Inactive kind (target kind b) := by
  cases kind <;>
    simp [SubsetCountBounds.Inactive,SubsetCardinality.cap,SubsetDuality.output,target,SubsetDuality.toggleGraph,
      SubsetDuality.setFlip,SubsetDuality.isCover]

theorem graph_irreflexive (b : Nat) (i : Fin (5+b)) : (graph b).adjacent i i=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have seen : (i.val,i.val)∈pairs := by simpa using List.contains_iff_mem.mp h
  have lt : ∀ uv : Nat × Nat,uv∈pairs → uv.1<uv.2 := by
    intro uv member
    simp [pairs] at member
    rcases member with rfl|rfl|rfl <;> decide
  exact Nat.lt_irrefl _ (lt _ seen)

theorem target_conflicts (kind : Kind) (b : Nat) : (SubsetRows.conflicts kind (target kind b)).length=3 := by
  cases kind with
  | independent => exact graph_edges b
  | cover => exact graph_edges b
  | clique =>
    change (FiniteGraphCounts.edges (GraphComplements.complement
      (GraphComplements.complement (graph b))).adjacent).length=3
    rw [show (GraphComplements.complement (GraphComplements.complement (graph b))).adjacent=(graph b).adjacent
      from funext (fun u => funext (fun v =>
        GraphComplements.double_irreflexive (graph b) (graph_irreflexive b) u v))]
    exact graph_edges b

theorem target_vector (kind : Kind) (b : Nat) :
    let p := target kind b
    (p.graph.n,edgeCount p.graph,p.bound)=
      match kind with
      | .independent => (b+5,3,0)
      | .cover => (b+5,3,(b+5 : Nat))
      | .clique => (b+5,(b+5)*(b+4)/2-3,0) := by
  cases kind with
  | independent =>
    change (5+b,edgeCount (graph b),0)=(b+5,3,0)
    rw [graph_edges,show 5+b=b+5 by omega]
  | cover =>
    change (5+b,edgeCount (graph b),((5+b : Nat) : Int)-0)=(b+5,3,((b+5 : Nat) : Int))
    rw [graph_edges,show 5+b=b+5 by omega,Int.sub_zero]
  | clique =>
    change (5+b,edgeCount (GraphComplements.complement (graph b)),0)=(b+5,(b+5)*(b+4)/2-3,0)
    rw [GraphComplements.edge_count,graph_edges]
    change (5+b,(5+b)*(5+b-1)/2-3,0)=_
    rw [show 5+b=b+5 by omega,show b+5-1=b+4 by omega]

def exact {P : Problem} (kind : Kind) (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    ParsimoniousReduction P (problem kind) :=
  ⟨fun p => target kind (b p),fun p => (source p).trans (code kind (b p))⟩

def strict {P : Problem} (kind : Kind) (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    UniformReduction P (problem kind) where
  map p := target kind (b p+1)
  factor _ := 2
  positive _ := by decide
  witnesses p := ((((source p).product (WitnessEquiv.refl (Fin 2))).trans
    (WitnessEquiv.finProduct (amount (b p)) 2 (by decide))).trans
    ((WitnessEquiv.finCast (RankedFifteenFrontier.next_amount (b p)).symm).trans (code kind (b p+1)))).symm

abbrev emptyTarget : Instance := ⟨⟨0,fun _ _ => false,fun _ _ => rfl⟩,0⟩

theorem decision_vector : (emptyTarget.graph.n,edgeCount emptyTarget.graph,emptyTarget.bound)=(0,0,0) := by
  decide +kernel

def decision {P : Problem} (kind : Kind) (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    DecisionReduction P (problem kind) := by
  have live : valid kind emptyTarget Fin.elim0 := by cases kind <;> decide +kernel
  exact ⟨fun _ => emptyTarget,fun p => ⟨fun _ => ⟨⟨Fin.elim0,live⟩⟩,
    fun _ => ⟨(source p).decode ⟨0,positive (b p)⟩⟩⟩⟩

end NPFormal.RankedFifteenSubset
