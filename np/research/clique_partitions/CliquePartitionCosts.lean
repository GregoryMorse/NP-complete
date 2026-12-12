import SatCliquePartitions
import NPFormal.BitCodes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CliquePartitionCosts
open CliquePartitionWords

theorem edge_tape_length (g : SymmetricGraphs.Instance) (tape : List (Fin g.n × Fin g.n))
    (unique : tape.Nodup) (exactMembership : ∀ a b,
      (a,b) ∈ tape ↔ a.val<b.val ∧ g.adjacent a b=true) :
    GraphComplements.edgeCount g=tape.length := by
  let actual := (FiniteGraphCounts.edgeEnumeration g.adjacent).values
  let labels := actual.map (fun e => e.val)
  have noRepeat : labels.Nodup :=
    (FiniteGraphCounts.edgeEnumeration g.adjacent).nodup.map _
      (fun _ _ ne eq => ne (Subtype.ext eq))
  have outer : labels ⊆ tape := by
    intro e found
    obtain ⟨index,_,rfl⟩ := List.mem_map.mp found
    exact (exactMembership _ _).mpr index.property
  have inner : tape ⊆ labels := by
    intro e found
    let actualEdge : FiniteGraphCounts.Edge g.adjacent := ⟨e,(exactMembership _ _).mp found⟩
    exact List.mem_map.mpr ⟨actualEdge,(FiniteGraphCounts.edgeEnumeration g.adjacent).complete _,rfl⟩
  have equal := Nat.le_antisymm (noRepeat.length_le_of_subset outer) (unique.length_le_of_subset inner)
  simpa only [labels,actual,List.length_map,FiniteGraphCounts.edgeEnumeration_length,
    GraphComplements.edgeCount] using equal

theorem listed_edges (g : ColorTableBridge.Graph) :
    GraphComplements.edgeCount (SatCliquePartitions.listed g)=g.edges.length := by
  apply edge_tape_length (SatCliquePartitions.listed g) g.edges g.distinct
  change ∀ a b : Fin g.n, (a,b)∈g.edges ↔ a.val<b.val ∧ (SatCliquePartitions.listed g).adjacent a b=true
  intro a b
  constructor
  · intro member
    have order := g.forward (a,b) member
    refine ⟨order,?_⟩
    change (if a.val<b.val then g.edges.contains (a,b) else g.edges.contains (b,a))=true
    rw [ite_eq_left order]
    exact List.contains_iff_mem.mpr member
  · rintro ⟨order,edge⟩
    change (if a.val<b.val then g.edges.contains (a,b) else g.edges.contains (b,a))=true at edge
    rw [ite_eq_left order] at edge
    exact List.contains_iff_mem.mp edge

theorem complement_sizes (g : ColorTableBridge.Graph) :
    let out := SatCliquePartitions.threeComplement g
    out.graph.n=g.n ∧ out.bound=3 ∧
      GraphComplements.edgeCount out.graph=g.n*(g.n-1)/2-g.edges.length := by
  refine ⟨rfl,rfl,?_⟩
  exact (GraphComplements.edge_count (SatCliquePartitions.listed g)).trans
    (congrArg (fun m => g.n*(g.n-1)/2-m) (listed_edges g))

def endpoints (n : Nat) (i : Fin n) : Fin (2*n) × Fin (2*n) :=
  (⟨2*i.val,by have := i.isLt; omega⟩,⟨2*i.val+1,by have := i.isLt; omega⟩)

theorem endpoints_injective (n : Nat) : Function.Injective (endpoints n) := by
  intro i j eq
  apply Fin.ext
  have same := congrArg (fun e : Fin (2*n) × Fin (2*n) => e.1.val) eq
  change 2*i.val=2*j.val at same
  omega

def matchingEdges (n : Nat) : List (Fin (2*n) × Fin (2*n)) :=
  (List.finRange n).map (endpoints n)

theorem matching_membership (n : Nat) (a b : Fin (2*n)) :
    (a,b) ∈ matchingEdges n ↔ a.val<b.val ∧ (MatchingPartitions.graph n).adjacent a b=true := by
  change (a,b) ∈ matchingEdges n ↔ a.val<b.val ∧ decide (a.val/2=b.val/2 ∧ a≠b)=true
  simp only [matchingEdges,List.mem_map,List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨i,same⟩
    have first := congrArg (fun e : Fin (2*n) × Fin (2*n) => e.1.val) same
    have second := congrArg (fun e : Fin (2*n) × Fin (2*n) => e.2.val) same
    change 2*i.val=a.val at first
    change 2*i.val+1=b.val at second
    exact ⟨by omega,by omega,fun equal => by have := congrArg Fin.val equal; omega⟩
  · rintro ⟨less,share,_⟩
    let i : Fin n := ⟨a.val/2,by have := a.isLt; omega⟩
    refine ⟨i,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change 2*(a.val/2)=a.val
      omega
    · change 2*(a.val/2)+1=b.val
      omega

theorem matching_edge_count (n : Nat) : GraphComplements.edgeCount (MatchingPartitions.graph n)=n := by
  have unique : (matchingEdges n).Nodup :=
    (List.nodup_finRange n).map _ (fun a b ne eq => ne (endpoints_injective n eq))
  exact (edge_tape_length (MatchingPartitions.graph n) (matchingEdges n) unique (matching_membership n)).trans
    (by change ((List.finRange n).map (endpoints n)).length=n
        rw [List.length_map,List.length_finRange])

def AtMostOneNeighbor (g : SymmetricGraphs.Instance) : Prop :=
  ∀ a b c,g.adjacent a b=true → g.adjacent a c=true → b=c

theorem matching_degree (n : Nat) : AtMostOneNeighbor (MatchingPartitions.graph n) := by
  intro a b c ab ac
  have ab' : a.val/2=b.val/2 ∧ a≠b := of_decide_eq_true ab
  have ac' : a.val/2=c.val/2 ∧ a≠c := of_decide_eq_true ac
  have distinct (i j : Fin (2*n)) (ne : i≠j) : i.val≠j.val := fun eq => ne (Fin.ext eq)
  apply Fin.ext
  have first := distinct a b ab'.2
  have second := distinct a c ac'.2
  have one := ab'.1
  have two := ac'.1
  omega

theorem degree_one_capacity (g : SymmetricGraphs.Instance) (degree : AtMostOneNeighbor g) :
    GraphComplements.edgeCount g*2≤g.n := by
  let edges := FiniteGraphCounts.edgeEnumeration g.adjacent
  let ends := edges.product BooleanGadgets.boolEnumeration
  let pick : FiniteGraphCounts.Edge g.adjacent × Bool → Fin g.n :=
    fun (p,last) => if last then p.val.2 else p.val.1
  have injective : Function.Injective pick := by
    rintro ⟨⟨⟨a,b⟩,ab,edge⟩,s⟩ ⟨⟨⟨c,d⟩,cd,edge'⟩,t⟩ same
    change (if s then b else a)=(if t then d else c) at same
    cases s <;> cases t
    · change a=c at same
      subst c
      have eq := degree a b d edge edge'
      subst d
      rfl
    · change a=d at same
      subst d
      have eq := degree a b c edge ((g.symmetric a c).trans edge')
      have labels := congrArg Fin.val eq
      change a.val<b.val at ab
      change c.val<a.val at cd
      omega
    · change b=c at same
      subst c
      have eq := degree b a d ((g.symmetric b a).trans edge) edge'
      have labels := congrArg Fin.val eq
      change a.val<b.val at ab
      change b.val<d.val at cd
      omega
    · change b=d at same
      subst d
      have eq := degree b a c ((g.symmetric b a).trans edge) ((g.symmetric b c).trans edge')
      subst c
      rfl
  have unique : (ends.values.map pick).Nodup :=
    ends.nodup.map pick (fun _ _ ne eq => ne (injective eq))
  have count := unique.length_le_of_subset (l₂:=List.finRange g.n) (fun i _ => List.mem_finRange i)
  simpa only [ends,edges,List.length_map,List.length_finRange,Enumeration.product_length,
    FiniteGraphCounts.edgeEnumeration_length,BooleanGadgets.boolEnumeration,List.length_cons,
    List.length_nil,GraphComplements.edgeCount] using count

/-- Every clique partition injects into a bit per original graph edge. -/
theorem edge_capacity (p : CliquePartitionWords.Instance) (n : Nat)
    (map : (Fin n → Bool) → Solutions problem p) (injective : Function.Injective map) :
    n≤GraphComplements.edgeCount p.graph := by
  let inBits := BitCodes.equivalence n
  let outBits := BitCodes.equivalence (GraphComplements.edgeCount p.graph)
  let retain := fun i => outBits.encode (edgeMask p (map (inBits.decode i)))
  have bound := FiniteGraphCounts.retained_vertices retain (fun _ _ same =>
    inBits.symm.encode_injective (injective (edge_mask_injective p (outBits.encode_injective same))))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2 : Nat))).mp bound

theorem exact_edge_minimum (p : CliquePartitionWords.Instance) (n : Nat)
    (codec : WitnessEquiv (Fin n → Bool) (Solutions problem p)) :
    GraphComplements.edgeCount (MatchingPartitions.graph n)≤GraphComplements.edgeCount p.graph := by
  rw [matching_edge_count]
  exact edge_capacity p n codec.encode (fun _ _ h => codec.encode_injective h)

def tagBit (q : Nat) (strict : 1<q) (b : Bool) : Fin q :=
  if b then ⟨1,strict⟩ else ⟨0,by omega⟩

theorem tag_bit_injective (q : Nat) (strict : 1<q) : Function.Injective (tagBit q strict) := by
  intro a b eq
  have values := congrArg Fin.val eq
  cases a <;> cases b <;> simp_all [tagBit]

theorem strict_edge_minimum (p : CliquePartitionWords.Instance) (n q : Nat) (strict : 1<q)
    (codec : WitnessEquiv (Solutions problem p) ((Fin n → Bool) × Fin q)) :
    GraphComplements.edgeCount (MatchingPartitions.graph (n+1))≤GraphComplements.edgeCount p.graph := by
  rw [matching_edge_count]
  let headTail := MatchingPartitions.bitsHead n
  let map := fun w => codec.decode ((headTail.encode w).2,tagBit q strict (headTail.encode w).1)
  apply edge_capacity p (n+1) map
  intro a b equal
  have pair := codec.symm.encode_injective equal
  apply headTail.encode_injective
  exact Prod.ext (tag_bit_injective q strict (congrArg Prod.snd pair)) (congrArg Prod.fst pair)

theorem exact_degree_one_minimum (p : CliquePartitionWords.Instance) (n : Nat)
    (degree : AtMostOneNeighbor p.graph) (codec : WitnessEquiv (Fin n → Bool) (Solutions problem p)) :
    2*n≤p.graph.n ∧ n≤GraphComplements.edgeCount p.graph := by
  have low := edge_capacity p n codec.encode (fun _ _ h => codec.encode_injective h)
  have fit := degree_one_capacity p.graph degree
  exact ⟨by omega,low⟩

theorem strict_degree_one_minimum (p : CliquePartitionWords.Instance) (n q : Nat) (strict : 1<q)
    (degree : AtMostOneNeighbor p.graph)
    (codec : WitnessEquiv (Solutions problem p) ((Fin n → Bool) × Fin q)) :
    2*(n+1)≤p.graph.n ∧ n+1≤GraphComplements.edgeCount p.graph := by
  have low := strict_edge_minimum p n q strict codec
  rw [matching_edge_count] at low
  have fit := degree_one_capacity p.graph degree
  exact ⟨by omega,low⟩

def strict_witnesses (n : Nat) :
    WitnessEquiv (Solutions problem (MatchingPartitions.target (n+1))) ((Fin n → Bool) × Fin 2) :=
  (MatchingPartitions.witnesses (n+1)).symm.trans <| (MatchingPartitions.bitsHead n).trans {
    encode p := (p.2,tagBit 2 (by decide) p.1)
    decode p := (decide (p.2.val=1),p.1)
    decode_encode := fun ⟨b,w⟩ => by cases b <;> rfl
    encode_decode := fun ⟨w,i⟩ => by
      refine Prod.ext rfl ?_
      apply Fin.ext
      have fit := i.isLt
      change (tagBit 2 (by decide) (decide (i.val=1))).val=i.val
      unfold tagBit
      by_cases one : i.val=1 <;> simp [one] <;> omega }

theorem decision_attained (n : Nat) : Nonempty (Solutions problem (MatchingPartitions.target 0)) ∧
    Nonempty (Solutions problem (MatchingPartitions.target n)) :=
  ⟨⟨(MatchingPartitions.witnesses 0).encode Fin.elim0⟩,⟨(MatchingPartitions.witnesses n).encode (fun _ => false)⟩⟩

end NPFormal.CliquePartitionCosts
