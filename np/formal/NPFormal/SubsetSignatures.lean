import NPFormal.SubsetBounds
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.SubsetSignatures
open SubsetDuality VertexSubsets GraphComplements

def pair {n : Nat} (u v : Fin n) : Fin n → Bool := fun i => decide (i=u ∨ i=v)

theorem independent_pair (g : SymmetricGraphs.Instance) (u v : Fin g.n) (different : u≠v) :
    independent g (pair u v) ↔ g.adjacent u v=false := by
  constructor
  · intro valid
    cases edge : g.adjacent u v with
    | false => rfl
    | true => exact False.elim (valid u v different edge ⟨by simp [pair],by simp [pair]⟩)
  · intro absent a b distinct edge both
    have first : a=u ∨ a=v := by simpa only [pair,decide_eq_true_eq] using both.1
    have last : b=u ∨ b=v := by simpa only [pair,decide_eq_true_eq] using both.2
    rcases first with rfl | rfl <;> rcases last with rfl | rfl
    · exact distinct rfl
    · simp [absent] at edge
    · have reverse := (g.symmetric _ _).trans absent
      simp [reverse] at edge
    · exact distinct rfl

theorem clique_pair (g : SymmetricGraphs.Instance) (u v : Fin g.n) (different : u≠v) :
    clique g (pair u v) ↔ g.adjacent u v=true := by
  constructor
  · intro valid
    exact valid u v different (by simp [pair]) (by simp [pair])
  · intro present a b distinct first last
    have selectedA : a=u ∨ a=v := by simpa only [pair,decide_eq_true_eq] using first
    have selectedB : b=u ∨ b=v := by simpa only [pair,decide_eq_true_eq] using last
    rcases selectedA with rfl | rfl <;> rcases selectedB with rfl | rfl
    · exact False.elim (distinct rfl)
    · exact present
    · exact (g.symmetric _ _).trans present
    · exact False.elim (distinct rfl)

def looseBound (kind : Kind) (n : Nat) : Int := if isCover kind then n else 0
def probe {n : Nat} (kind : Kind) (u v : Fin n) := if isCover kind then negate (pair u v) else pair u v
def edgeSignature (kind : Kind) (edge : Bool) : Prop := if isClique kind then edge=true else edge=false

theorem probe_valid (kind : Kind) (g : SymmetricGraphs.Instance) (u v : Fin g.n) (different : u≠v) :
    valid kind ⟨g,looseBound kind g.n⟩ (probe kind u v) ↔ edgeSignature kind (g.adjacent u v) := by
  cases kind
  · change (0≤(card (pair u v) : Int) ∧ independent g (pair u v)) ↔ g.adjacent u v=false
    exact ⟨fun h => (independent_pair g u v different).mp h.2,
      fun h => ⟨by omega,(independent_pair g u v different).mpr h⟩⟩
  · change ((card (negate (pair u v)) : Int)≤(g.n : Int) ∧ cover g (negate (pair u v))) ↔
      g.adjacent u v=false
    have capacity := complement_card (pair u v)
    have shape : cover g (negate (pair u v)) ↔ g.adjacent u v=false := by
      rw [cover_negate_independent,negate_negate,independent_pair g u v different]
    exact ⟨fun h => shape.mp h.2,fun h => ⟨by omega,shape.mpr h⟩⟩
  · change (0≤(card (pair u v) : Int) ∧ clique g (pair u v)) ↔ g.adjacent u v=true
    exact ⟨fun h => (clique_pair g u v different).mp h.2,
      fun h => ⟨by omega,(clique_pair g u v different).mpr h⟩⟩

def replacement (g : SymmetricGraphs.Instance) (adjacent : Fin g.n → Fin g.n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) : SymmetricGraphs.Instance :=
  ⟨g.n,adjacent,symmetric⟩

theorem signature_unique (kind : Kind) (g : SymmetricGraphs.Instance)
    (adjacent : Fin g.n → Fin g.n → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (same : ∀ w, valid kind ⟨g,looseBound kind g.n⟩ w ↔
      valid kind ⟨replacement g adjacent symmetric,looseBound kind g.n⟩ w)
    (u v : Fin g.n) (different : u≠v) : g.adjacent u v=adjacent u v := by
  have agreement := (probe_valid kind g u v different).symm.trans
    ((same (probe kind u v)).trans (probe_valid kind (replacement g adjacent symmetric) u v different))
  change edgeSignature kind (g.adjacent u v) ↔ edgeSignature kind (adjacent u v) at agreement
  cases kind <;> cases first : g.adjacent u v <;> cases last : adjacent u v <;>
    simp [edgeSignature,isClique,first,last] at agreement ⊢

theorem signature_edges (kind : Kind) (g : SymmetricGraphs.Instance)
    (adjacent : Fin g.n → Fin g.n → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (same : ∀ w, valid kind ⟨g,looseBound kind g.n⟩ w ↔
      valid kind ⟨replacement g adjacent symmetric,looseBound kind g.n⟩ w) :
    edgeCount (replacement g adjacent symmetric)=edgeCount g := by
  apply congrArg List.length
  apply List.filter_congr
  intro p member
  have less := (PermutationMatrix.mem_pairs g.n p.1 p.2).mp member
  have different : p.1≠p.2 := by intro equal; have values := congrArg Fin.val equal; omega
  exact (signature_unique kind g adjacent symmetric same p.1 p.2 different).symm

def boundMap (source target : Kind) (n : Nat) (k : Int) : Int :=
  if setFlip source target then (n : Int)-k else k

theorem bound_involution (source target : Kind) (n : Nat) (k : Int) :
    boundMap source target n (boundMap source target n k)=k := by
  unfold boundMap
  cases setFlip source target <;> simp <;> omega

/-- The graph must be independent of k; the bound and Boolean codec are fixed. -/
theorem target_semantics (source target : Kind) (g : SymmetricGraphs.Instance)
    (adjacent : Fin g.n → Fin g.n → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (correct : ∀ k w, valid source ⟨g,k⟩ w ↔
      valid target ⟨replacement g adjacent symmetric,boundMap source target g.n k⟩ (convert source target w))
    (k : Int) (w : Fin g.n → Bool) :
    valid target ⟨(output source target ⟨g,0⟩).graph,k⟩ w ↔
      valid target ⟨replacement g adjacent symmetric,k⟩ w := by
  let originalBound := boundMap source target g.n k
  let originalWord := convert source target w
  have agree := (semantics source target ⟨g,originalBound⟩ originalWord).symm.trans
    (correct originalBound originalWord)
  change valid target ⟨(output source target ⟨g,0⟩).graph,boundMap source target g.n originalBound⟩
      (convert source target originalWord) ↔
    valid target ⟨replacement g adjacent symmetric,boundMap source target g.n originalBound⟩
      (convert source target originalWord) at agree
  have bound := bound_involution source target g.n k
  have word := convert_involution source target w
  have args : (boundMap source target g.n originalBound,convert source target originalWord)=(k,w) :=
    Prod.ext bound word
  have first := congrArg (fun args : Int × (Fin g.n → Bool) =>
    valid target ⟨(output source target ⟨g,0⟩).graph,args.1⟩ args.2) args
  have last := congrArg (fun args : Int × (Fin g.n → Bool) =>
    valid target ⟨replacement g adjacent symmetric,args.1⟩ args.2) args
  exact (Iff.of_eq first).symm.trans (agree.trans (Iff.of_eq last))

theorem fixed_codec_edges (source target : Kind) (g : SymmetricGraphs.Instance)
    (adjacent : Fin g.n → Fin g.n → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (correct : ∀ k w, valid source ⟨g,k⟩ w ↔
      valid target ⟨replacement g adjacent symmetric,boundMap source target g.n k⟩ (convert source target w))
    (k : Int) : edgeCount (replacement g adjacent symmetric)=edgeCount (output source target ⟨g,k⟩).graph := by
  exact signature_edges target (output source target ⟨g,0⟩).graph adjacent symmetric
    (fun w => target_semantics source target g adjacent symmetric correct _ w)

def candidateWitnesses (source target : Kind) (g : SymmetricGraphs.Instance)
    (adjacent : Fin g.n → Fin g.n → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (correct : ∀ k w, valid source ⟨g,k⟩ w ↔
      valid target ⟨replacement g adjacent symmetric,boundMap source target g.n k⟩ (convert source target w))
    (k : Int) : WitnessEquiv (Solutions (problem source) ⟨g,k⟩)
      (Solutions (problem target) ⟨replacement g adjacent symmetric,boundMap source target g.n k⟩) where
  encode w := ⟨convert source target w.val,(correct k w.val).mp w.property⟩
  decode w := ⟨convert source target w.val,(correct k (convert source target w.val)).mpr (by
    have same := congrArg (fun z : Fin g.n → Bool =>
      valid target ⟨replacement g adjacent symmetric,boundMap source target g.n k⟩ z)
      (convert_involution source target w.val)
    exact Eq.mpr same w.property)⟩
  decode_encode w := Subtype.ext (convert_involution source target w.val)
  encode_decode w := Subtype.ext (convert_involution source target w.val)

theorem candidate_factor_one (source target : Kind) (g : SymmetricGraphs.Instance)
    (adjacent : Fin g.n → Fin g.n → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (correct : ∀ k w, valid source ⟨g,k⟩ w ↔
      valid target ⟨replacement g adjacent symmetric,boundMap source target g.n k⟩ (convert source target w))
    (k : Int)
    [BEq (Solutions (problem target) ⟨replacement g adjacent symmetric,boundMap source target g.n k⟩)]
    [LawfulBEq (Solutions (problem target) ⟨replacement g adjacent symmetric,boundMap source target g.n k⟩)]
    (original : Enumeration (Solutions (problem source) ⟨g,k⟩))
    (transformed : Enumeration (Solutions (problem target) ⟨replacement g adjacent symmetric,boundMap source target g.n k⟩))
    (positive : 0<original.values.length) (q : Nat)
    (factor : transformed.values.length=original.values.length*q) : q=1 :=
  witness_factor_one (candidateWitnesses source target g adjacent symmetric correct k) original transformed positive q factor

theorem fixed_codec_optimum (source target : Kind) (g : SymmetricGraphs.Instance)
    (adjacent : Fin g.n → Fin g.n → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (correct : ∀ k w, valid source ⟨g,k⟩ w ↔
      valid target ⟨replacement g adjacent symmetric,boundMap source target g.n k⟩ (convert source target w))
    (k : Int) (b idBits : Nat) (positiveBits : 0<b)
    (thresholdFits : SignedWidths.fits (boundMap source target g.n k) b)
    (positiveIds : 0<idBits) (idFits : g.n-1<2^idBits) :
    let result := SubsetBounds.parameters target (output source target ⟨g,k⟩)
    result.vertices=(replacement g adjacent symmetric).n ∧
      result.edges=edgeCount (replacement g adjacent symmetric) ∧
      result.threshold=boundMap source target g.n k ∧ result.thresholdBits≤b ∧
      result.vertexIdBits≤idBits ∧ result.witnessBits=g.n := by
  exact ⟨rfl,(fixed_codec_edges source target g adjacent symmetric correct k).symm,rfl,
    SignedWidths.minimum _ b positiveBits thresholdFits,
    BinaryWidths.minimum _ idBits positiveIds idFits,rfl⟩

end NPFormal.SubsetSignatures
