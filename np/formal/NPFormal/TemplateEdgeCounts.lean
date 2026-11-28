import NPFormal.FiniteEdgeCodes
import NPFormal.UniformCycleTemplate
import NPFormal.ModelSuccessor
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.TemplateEdgeCounts
open FiniteGraphCounts UniformCycleTemplate

def coordinates (n k : Nat) (large : 2≤k) : WitnessEquiv (Fin n × Fin k) (Fin (n*k)) :=
  WitnessEquiv.finProduct n k (by omega)

def inPort (k : Nat) (large : 2≤k) : Fin k := ⟨0,by omega⟩
def outPort (k : Nat) (large : 2≤k) : Fin k := ⟨k-1,by omega⟩

theorem ports_ne (k : Nat) (large : 2≤k) : outPort k large≠inPort k large := by
  intro same
  have values := congrArg Fin.val same
  change k-1=0 at values
  omega

abbrev TargetEdges {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance) :=
  Edge (compiledGraph (by omega) t g).adjacent

abbrev Code {k : Nat} (t : Template k) (g : DirectedSplit.Instance) :=
  (Fin g.n × Edge t.adjacent) ⊕ Arc g.adjacent

theorem adjacent_ports {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance)
    (x y : Fin g.n × Fin k) :
    (compiledGraph (by omega) t g).adjacent ((coordinates g.n k large).encode x)
      ((coordinates g.n k large).encode y)=portAdjacent t g.adjacent x y := by
  change portAdjacent t g.adjacent
    ((coordinates g.n k large).decode ((coordinates g.n k large).encode x))
    ((coordinates g.n k large).decode ((coordinates g.n k large).encode y))=portAdjacent t g.adjacent x y
  rw [(coordinates g.n k large).decode_encode,(coordinates g.n k large).decode_encode]

theorem port_symmetric {n k : Nat} (t : Template k) (source : Fin n → Fin n → Bool)
    (x y : Fin n × Fin k) : portAdjacent t source x y=portAdjacent t source y x := by
  have internal : (x.1 == y.1 && t.adjacent x.2 y.2)=(y.1 == x.1 && t.adjacent y.2 x.2) := by
    have swap : (x.1 == y.1)=(y.1 == x.1) := by
      by_cases same : x.1=y.1
      · simp [same]
      · exact (beq_eq_false_iff_ne.mpr same).trans (beq_eq_false_iff_ne.mpr (Ne.symm same)).symm
    rw [t.symmetric]
    rw [swap]
  simp only [portAdjacent,internal,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]

theorem symmetric {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance)
    (x y : Fin (g.n*k)) : (compiledGraph (by omega) t g).adjacent x y=(compiledGraph (by omega) t g).adjacent y x :=
  port_symmetric t g.adjacent _ _

theorem no_loops {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance)
    (x : Fin (g.n*k)) : (compiledGraph (by omega) t g).adjacent x x=false := by
  change portAdjacent t g.adjacent ((coordinates g.n k large).decode x) ((coordinates g.n k large).decode x)=false
  simp [portAdjacent,crossing,t.noLoops]

def internalEdge {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance)
    (p : Fin g.n × Edge t.adjacent) : TargetEdges large t g :=
  ⟨((coordinates g.n k large).encode (p.1,p.2.val.1),(coordinates g.n k large).encode (p.1,p.2.val.2)),by
    constructor
    · change p.1.val*k+p.2.val.1.val<p.1.val*k+p.2.val.2.val
      have := p.2.property.1
      omega
    · rw [adjacent_ports]
      simp [portAdjacent,p.2.property.2]⟩

def externalEdge {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance)
    (a : Arc g.adjacent) : TargetEdges large t g :=
  FiniteEdgeCodes.sorted _ (symmetric large t g)
    ((coordinates g.n k large).encode (a.val.1,outPort k large))
    ((coordinates g.n k large).encode (a.val.2,inPort k large)) (by
      intro same
      exact a.property.1 (congrArg Prod.fst ((coordinates g.n k large).encode_injective same))) (by
      rw [adjacent_ports]
      simp [portAdjacent,crossing,inPort,outPort,a.property.1,a.property.2])

def encode {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance) : Code t g → TargetEdges large t g
  | .inl p => internalEdge large t g p
  | .inr a => externalEdge large t g a

theorem crossing_true {n k : Nat} (large : 2≤k) (source : Fin n → Fin n → Bool)
    (x y : Fin n × Fin k) : crossing source x y=true ↔
    x.2=outPort k large ∧ y.2=inPort k large ∧ x.1≠y.1 ∧ source x.1 y.1=true := by
  simp [crossing,Fin.ext_iff,outPort,inPort,and_assoc]

theorem external_cases {n k : Nat} (large : 2≤k) (t : Template k)
    (source : Fin n → Fin n → Bool) (x y : Fin n × Fin k) (different : x.1≠y.1)
    (edge : portAdjacent t source x y=true) :
    (x.2=outPort k large ∧ y.2=inPort k large ∧ source x.1 y.1=true) ∨
    (y.2=outPort k large ∧ x.2=inPort k large ∧ source y.1 x.1=true) := by
  have cases : crossing source x y=true ∨ crossing source y x=true := by
    simpa only [portAdjacent,Bool.or_eq_true,beq_eq_false_iff_ne.mpr different,
      Bool.false_and,Bool.false_eq_true,false_or] using edge
  rcases cases with front | back
  · have shape := (crossing_true large source x y).mp front
    exact Or.inl ⟨shape.1,shape.2.1,shape.2.2.2⟩
  · have shape := (crossing_true large source y x).mp back
    exact Or.inr ⟨shape.1,shape.2.1,shape.2.2.2⟩

theorem forward_external {n k : Nat} (large : 2≤k) (t : Template k)
    (source : Fin n → Fin n → Bool) (x y : Fin n × Fin k) (different : x.1≠y.1)
    (atOut : x.2=outPort k large) (edge : portAdjacent t source x y=true) :
    y.2=inPort k large ∧ source x.1 y.1=true := by
  rcases external_cases large t source x y different edge with front | back
  · exact front.2
  · exact False.elim (ports_ne k large (atOut.symm.trans back.2.1))

theorem backward_external {n k : Nat} (large : 2≤k) (t : Template k)
    (source : Fin n → Fin n → Bool) (x y : Fin n × Fin k) (different : x.1≠y.1)
    (notOut : x.2≠outPort k large) (edge : portAdjacent t source x y=true) :
    y.2=outPort k large ∧ x.2=inPort k large ∧ source y.1 x.1=true := by
  rcases external_cases large t source x y different edge with front | back
  · exact False.elim (notOut front.1)
  · exact back

theorem decoded_edge {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance)
    (e : TargetEdges large t g) : portAdjacent t g.adjacent
    ((coordinates g.n k large).decode e.val.1) ((coordinates g.n k large).decode e.val.2)=true := e.property.2

theorem decoded_less {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance)
    (e : TargetEdges large t g) :
    ((coordinates g.n k large).decode e.val.1).1.val*k+((coordinates g.n k large).decode e.val.1).2.val <
      ((coordinates g.n k large).decode e.val.2).1.val*k+((coordinates g.n k large).decode e.val.2).2.val := by
  have inequality : ((coordinates g.n k large).encode ((coordinates g.n k large).decode e.val.1)).val <
      ((coordinates g.n k large).encode ((coordinates g.n k large).decode e.val.2)).val := by
    rw [(coordinates g.n k large).encode_decode e.val.1,(coordinates g.n k large).encode_decode e.val.2]
    exact e.property.1
  exact inequality

def decode {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance)
    (e : TargetEdges large t g) : Code t g :=
  let x := (coordinates g.n k large).decode e.val.1
  let y := (coordinates g.n k large).decode e.val.2
  if same : x.1=y.1 then
    .inl (x.1,⟨(x.2,y.2),by
      change x.2.val<y.2.val
      have less := decoded_less large t g e
      change x.1.val*k+x.2.val<y.1.val*k+y.2.val at less
      rw [same] at less
      omega,by
      have edge := decoded_edge large t g e
      change portAdjacent t g.adjacent x y=true at edge
      simpa [portAdjacent,crossing,same] using edge⟩)
  else if atOut : x.2=outPort k large then
    .inr ⟨(x.1,y.1),same,(forward_external large t g.adjacent x y same atOut (decoded_edge large t g e)).2⟩
  else
    .inr ⟨(y.1,x.1),Ne.symm same,(backward_external large t g.adjacent x y same atOut (decoded_edge large t g e)).2.2⟩

theorem external_endpoints {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance)
    (a : Arc g.adjacent) :
    (externalEdge large t g a).val=((coordinates g.n k large).encode (a.val.1,outPort k large),
      (coordinates g.n k large).encode (a.val.2,inPort k large)) ∨
    (externalEdge large t g a).val=((coordinates g.n k large).encode (a.val.2,inPort k large),
      (coordinates g.n k large).encode (a.val.1,outPort k large)) := by
  unfold externalEdge
  apply FiniteEdgeCodes.sorted_cases

theorem decode_encode {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance)
    (code : Code t g) : decode large t g (encode large t g code)=code := by
  cases code with
  | inl p =>
    simp only [encode,decode,internalEdge,(coordinates g.n k large).decode_encode]
    simp
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact Prod.eta p.2.val
  | inr a =>
    rcases external_endpoints large t g a with forward | backward
    · simp only [encode,decode,forward,(coordinates g.n k large).decode_encode]
      simp [a.property.1]
      exact congrArg Sum.inr (Subtype.ext (Prod.eta a.val))
    · simp only [encode,decode,backward,(coordinates g.n k large).decode_encode]
      simp [Ne.symm a.property.1,
        Ne.symm (ports_ne k large)]
      exact congrArg Sum.inr (Subtype.ext (Prod.eta a.val))

theorem encode_decode {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance)
    (e : TargetEdges large t g) : encode large t g (decode large t g e)=e := by
  unfold decode
  dsimp only
  split
  · next same =>
    change internalEdge large t g _=e
    apply Subtype.ext
    apply Prod.ext
    · exact (coordinates g.n k large).encode_decode e.val.1
    · change (coordinates g.n k large).encode
        (((coordinates g.n k large).decode e.val.1).1,((coordinates g.n k large).decode e.val.2).2)=e.val.2
      rw [same]
      exact (coordinates g.n k large).encode_decode e.val.2
  · next different =>
    split
    · next atOut =>
      change externalEdge large t g _=e
      unfold externalEdge
      apply FiniteEdgeCodes.sorted_unique
      apply Or.inl
      apply Prod.ext
      · exact ((coordinates g.n k large).encode_decode e.val.1).symm.trans
          (congrArg (fun r => (coordinates g.n k large).encode
            (((coordinates g.n k large).decode e.val.1).1,r)) atOut)
      · have atIn := (forward_external large t g.adjacent _ _ different atOut (decoded_edge large t g e)).1
        exact ((coordinates g.n k large).encode_decode e.val.2).symm.trans
          (congrArg (fun r => (coordinates g.n k large).encode
            (((coordinates g.n k large).decode e.val.2).1,r)) atIn)
    · next notOut =>
      change externalEdge large t g _=e
      unfold externalEdge
      apply FiniteEdgeCodes.sorted_unique
      apply Or.inr
      apply Prod.ext
      · have atIn := (backward_external large t g.adjacent _ _ different notOut (decoded_edge large t g e)).2.1
        exact ((coordinates g.n k large).encode_decode e.val.1).symm.trans
          (congrArg (fun r => (coordinates g.n k large).encode
            (((coordinates g.n k large).decode e.val.1).1,r)) atIn)
      · have atOut := (backward_external large t g.adjacent _ _ different notOut (decoded_edge large t g e)).1
        exact ((coordinates g.n k large).encode_decode e.val.2).symm.trans
          (congrArg (fun r => (coordinates g.n k large).encode
            (((coordinates g.n k large).decode e.val.2).1,r)) atOut)

def witnesses {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance) :
    WitnessEquiv (Code t g) (TargetEdges large t g) :=
  ⟨encode large t g,decode large t g,decode_encode large t g,encode_decode large t g⟩

theorem edge_count {k : Nat} (large : 2≤k) (t : Template k) (g : DirectedSplit.Instance) :
    (edges (compiledGraph (by omega) t g).adjacent).length=
      g.n*(edges t.adjacent).length+(HamiltonianBounds.arcs g.adjacent).length := by
  classical
  letI : BEq (Code t g) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Code t g) := {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  let enumeration := ((finEnumeration g.n).product (edgeEnumeration t.adjacent)).sum (arcEnumeration g.adjacent)
  have count := witness_count_eq (witnesses large t g).symm (edgeEnumeration _) enumeration
  simpa only [edgeEnumeration_length,enumeration,Enumeration.sum_length,Enumeration.product_length,
    finEnumeration,List.length_finRange,arcEnumeration_length] using count

end NPFormal.TemplateEdgeCounts
