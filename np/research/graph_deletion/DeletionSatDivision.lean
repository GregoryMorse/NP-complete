import DeletionPortProduct
import DeletionSatDecision
import NPFormal.SupportCompression
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionSatDivision
open DeletionSatSource (Tables Live Target portProblem coreWitnesses)
open DeletionTupleGraph (baseEdges conflict fan isolated owner clique_blocks conflict_iff edge_member_iff)
open DeletionSatIsolation (base_edges_nodup isolated_within_block unusedCount doubled_unused)
open DeletionPortSwitches (Islands oriented_edge_injective)
open DeletionFan (edge edge_member)
open DeletionPorts (Arc Direction accepts origin destination)

abbrev graph (p : CNF) := DeletionSatDecision.oneCopy (fan (Tables p))

def marked (p : CNF) : Fin (graph p).edges.length → Bool :=
  let original := fan (Tables p)
  fun i => decide (original.width i=2)

theorem marked_iff (p : CNF) (i : Fin (graph p).edges.length) :
    marked p i=isolated (Tables p) (edge (graph p) i) := by
  have width := DeletionTupleGraph.width_from_isolation (Tables p) i
  have equality := congrArg (fun r : Nat => decide (r=2)) width
  change marked p i=decide ((if isolated (Tables p) (edge (graph p) i) then 2 else 1)=2) at equality
  have tested : ∀ b : Bool,decide ((if b then 2 else 1)=2)=b := by decide
  exact equality.trans (tested _)

theorem separated (p : CNF) (a b : Direction (graph p))
    (alone : marked p a.1=true) (same : origin (graph p) a=origin (graph p) b) : a=b := by
  let f := Tables p
  let g := graph p
  have ordered (i : Fin g.edges.length) : (edge g i).1.val<(edge g i).2.val :=
    ((edge_member_iff f _ _).mp (edge_member g i)).1
  have neighbor : DeletionCliqueBudget.adjacent (baseEdges f) (origin g b) (destination g b) := by
    obtain ⟨j,rev⟩ := b
    cases rev
    · exact Or.inl (edge_member g j)
    · exact Or.inr (edge_member g j)
  have connected : (conflict f).adjacent (origin g a) (destination g b)=true := by
    exact same.symm ▸ ((conflict_iff f _ _).mp neighbor)
  have only := (Bool.and_eq_true _ _).mp ((marked_iff p a.1).symm.trans alone)
  have sameDest : destination g b=destination g a := by
    obtain ⟨i,rev⟩ := a
    cases rev
    · exact (DeletionTupleGraph.only_neighbor_iff f _ _).mp only.1 _ connected
    · exact (DeletionTupleGraph.only_neighbor_iff f _ _).mp only.2 _ connected
  exact oriented_edge_injective g (base_edges_nodup f) ordered a b same sameDest.symm

def islands (p : CNF) : Islands (graph p) := ⟨marked p,fun _ _ => rfl,separated p⟩

def certificate (p : CNF) (live : Live p) :
    DeletionPortProduct.Certificate (graph p) (islands p) (TableIncidence.order (Tables p)) where
  owner := owner (Tables p)
  fits := DeletionSatSource.capacity p live
  blocks := clique_blocks (Tables p)
  positive _ := Nat.le_refl 1
  oneBlock i mark := isolated_within_block p _ (edge_member (graph p) i)
    ((marked_iff p i).symm.trans mark)
  protects i no _ same := by
    have small : (fan (Tables p)).width i=1 := by
      have width := DeletionTupleGraph.width_from_isolation (Tables p) i
      change (fan (Tables p)).width i=(if isolated (Tables p) (edge (graph p) i) then 2 else 1) at width
      have absent : isolated (Tables p) (edge (graph p) i)=false := (marked_iff p i).symm.trans no
      exact width.trans (by simp [absent])
    exact DeletionTupleGraph.protect_one_copy (Tables p) (LocalTupleClauses.normal p) (fun _ => rfl) i small same

def tagWords {n : Nat} {g : DeletionFan.Fan n} (b : Islands g) :
    WitnessEquiv (DeletionPortProduct.Tags b) (Fin (SupportCompression.size b.marked) → Bool) where
  encode t := SupportCompression.restrict b.marked t.val
  decode w := ⟨SupportCompression.join b.marked (w,fun _ => false),fun i absent => by
    simp [SupportCompression.join,absent]⟩
  decode_encode t := by
    apply Subtype.ext
    funext i
    cases h : b.marked i
    · simp [SupportCompression.join,h,t.property i h]
    · simp [SupportCompression.join,SupportCompression.restrict,h,(SupportCompression.selected b.marked).index.decode_encode]
  encode_decode w := congrArg Prod.fst
    ((SupportCompression.split b.marked).encode_decode (w,fun _ => false))

theorem marked_count (p : CNF) (live : Live p) :
    SupportCompression.size (islands p).marked=unusedCount p := by
  rw [SupportCompression.size,SupportCompression.selected,FiniteModels.filterEnumeration_length]
  exact doubled_unused p live

def factor (p : CNF) : Nat :=
  if ([] : List (Literal p.n))∈LocalTupleClauses.clauses p then 1 else 2^(unusedCount p)

theorem factor_positive (p : CNF) : 0<factor p := by
  unfold factor
  split
  · exact Nat.one_pos
  · exact Nat.two_pow_pos _

def unsigned {n : Nat} (g : DeletionFan.Fan n) (k : Nat) :
    WitnessEquiv (Solutions portProblem ⟨n,g,(k : Int)⟩) {w // accepts g k w} :=
  (WitnessEquiv.refl (Arc g → Bool)).restrict _ _ (fun w => by
    change ((0 : Int)≤(k : Int) ∧ accepts g (k : Int).toNat w) ↔ accepts g k w
    simp)

def witnesses (p : CNF) :
    WitnessEquiv (Solutions portProblem (DeletionSatDecision.output p)) (Solutions satProblem p × Fin (factor p)) := by
  by_cases live : Live p
  · unfold DeletionSatDecision.output factor
    rw [ite_eq_right live,ite_eq_right live]
    let ranks := (tagWords (islands p)).trans (BitCodes.equivalence (SupportCompression.size (islands p).marked))
    let changeCount := GraphVertexCodec.castTypes
      (congrArg (fun a : Nat => Fin (2^a)) (marked_count p live))
    exact ((unsigned (graph p) _).trans (DeletionPortProduct.witnesses (certificate p live))).trans
      ((coreWitnesses p live).symm.product (ranks.trans changeCount))
  · have empty : ([] : List (Literal p.n))∈LocalTupleClauses.clauses p := Classical.byContradiction live
    unfold DeletionSatDecision.output factor
    rw [ite_eq_left empty,ite_eq_left empty]
    have noTarget (w : Solutions portProblem DeletionSatSource.impossible) : False := by
      have bound : (0 : Int)≤ -1 := w.property.1
      omega
    have noSource := SatIndependentSet.impossible p empty
    exact ⟨fun w => (noTarget w).elim,fun w => (noSource w.1).elim,
      fun w => (noTarget w).elim,fun w => (noSource w.1).elim⟩

def reduction : UniformReduction NumericRoutes.threeSatProblem portProblem where
  map p := DeletionSatDecision.output p.val
  factor p := factor p.val
  positive p := factor_positive p.val
  witnesses p := witnesses p.val

theorem count_law (p : CNF) [BEq (Solutions satProblem p)] [LawfulBEq (Solutions satProblem p)]
    (source : Enumeration (Solutions satProblem p))
    (target : Enumeration (Solutions portProblem (DeletionSatDecision.output p))) :
    target.values.length=source.values.length*factor p :=
  uniform_count_eq (witnesses p) source target

theorem recover_count (p : CNF) [BEq (Solutions satProblem p)] [LawfulBEq (Solutions satProblem p)]
    (source : Enumeration (Solutions satProblem p))
    (target : Enumeration (Solutions portProblem (DeletionSatDecision.output p))) :
    target.values.length/factor p=source.values.length :=
  uniform_count_recover (witnesses p) (factor_positive p) source target

theorem live_dimensions (p : CNF) (live : Live p) :
    let g := (DeletionSatDecision.output p).graph
    (DeletionPorts.emittedVertices g).length=2*(conflict (Tables p)).n ∧
    (DeletionPorts.emittedEdges g).length=(conflict (Tables p)).n+2*(baseEdges (Tables p)).length := by
  unfold DeletionSatDecision.output
  rw [ite_eq_right live]
  exact (DeletionSatDecision.one_copy_sizes (fan (Tables p))).2.2

theorem strict_saving (p : CNF) (live : Live p) (unused : 0<unusedCount p) :
    1<factor p ∧
      (DeletionPorts.emittedVertices (DeletionSatDecision.output p).graph).length<
        (DeletionPorts.emittedVertices (DeletionSatSource.output p).graph).length ∧
      (DeletionPorts.emittedEdges (DeletionSatDecision.output p).graph).length<
        (DeletionPorts.emittedEdges (DeletionSatSource.output p).graph).length := by
  have divided := live_dimensions p live
  have exactSizes := DeletionSatIsolation.live_sizes p live
  have power : (2 : Nat)^1≤2^(unusedCount p) := Nat.pow_le_pow_right (by decide) unused
  refine ⟨?_,by omega,by omega⟩
  unfold factor
  rw [ite_eq_right live]
  omega

end NPFormal.DeletionSatDivision
