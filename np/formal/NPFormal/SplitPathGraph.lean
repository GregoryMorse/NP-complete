import NPFormal.TraversalNeighbors
import NPFormal.FiniteGraphCounts
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.SplitPathGraph
open PermutationMatrix HamiltonianMatrix TraversalNeighbors

abbrev Port (n : Nat) := Fin n × Fin 3

def coordinates (n : Nat) : WitnessEquiv (Port n) (Fin (n*3)) :=
  WitnessEquiv.finProduct n 3 (by decide)

def internal {n : Nat} (x y : Port n) : Bool :=
  decide (x.1=y.1 ∧ (x.2.val+1=y.2.val ∨ y.2.val+1=x.2.val))

def crossing {n : Nat} (adjacent : Fin n → Fin n → Bool) (x y : Port n) : Bool :=
  x.2.val == 2 && y.2.val == 0 && x.1 != y.1 && adjacent x.1 y.1

def portAdjacent {n : Nat} (adjacent : Fin n → Fin n → Bool) (x y : Port n) : Bool :=
  internal x y || crossing adjacent x y || crossing adjacent y x

theorem port_symmetric {n : Nat} (adjacent : Fin n → Fin n → Bool) (x y : Port n) :
    portAdjacent adjacent x y=portAdjacent adjacent y x := by
  have same : internal x y=internal y x := by
    simp only [internal,eq_comm,or_comm]
  simp only [portAdjacent,same,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]

def adjacent {n : Nat} (source : Fin n → Fin n → Bool) (x y : Fin (n*3)) : Bool :=
  portAdjacent source ((coordinates n).decode x) ((coordinates n).decode y)

theorem symmetric {n : Nat} (source : Fin n → Fin n → Bool) (x y : Fin (n*3)) :
    adjacent source x y=adjacent source y x := port_symmetric source _ _

theorem adjacent_ports {n : Nat} (source : Fin n → Fin n → Bool) (x y : Port n) :
    adjacent source ((coordinates n).encode x) ((coordinates n).encode y)=portAdjacent source x y := by
  simp only [adjacent,(coordinates n).decode_encode]

theorem middle_neighbors {n : Nat} (source : Fin n → Fin n → Bool) (u : Fin n) (v : Port n)
    (edge : portAdjacent source (u,1) v=true) : v=(u,0) ∨ v=(u,2) := by
  simp only [portAdjacent,internal,crossing] at edge
  simp at edge
  rcases edge with ⟨same,front | back⟩
  · apply Or.inr
    apply Prod.ext same.symm
    apply Fin.ext
    change v.2.val=2
    omega
  · apply Or.inl
    apply Prod.ext same.symm
    apply Fin.ext
    change v.2.val=0
    omega

theorem flat_middle_neighbors {n : Nat} (source : Fin n → Fin n → Bool) (u : Fin n)
    (v : Fin (n*3)) (edge : adjacent source ((coordinates n).encode (u,1)) v=true) :
    v=(coordinates n).encode (u,0) ∨ v=(coordinates n).encode (u,2) := by
  change portAdjacent source ((coordinates n).decode ((coordinates n).encode (u,1)))
    ((coordinates n).decode v)=true at edge
  rw [(coordinates n).decode_encode] at edge
  rcases middle_neighbors source u ((coordinates n).decode v) edge with left | right
  · exact Or.inl (by rw [← left,(coordinates n).encode_decode])
  · exact Or.inr (by rw [← right,(coordinates n).encode_decode])

theorem out_neighbors {n : Nat} (source : Fin n → Fin n → Bool) (u : Fin n) (v : Port n)
    (edge : portAdjacent source (u,2) v=true) :
    v=(u,1) ∨ ∃ w, v=(w,0) ∧ u≠w ∧ source u w=true := by
  simp [portAdjacent,internal,crossing] at edge
  rcases edge with inside | outside
  · apply Or.inl
    apply Prod.ext inside.1.symm
    apply Fin.ext
    change v.2.val=1
    have bound := v.2.isLt
    rcases inside.2 with impossible | small
    · omega
    · omega
  · refine Or.inr ⟨v.1,?_,outside.1.2,outside.2⟩
    apply Prod.ext
    · rfl
    · exact outside.1.1

theorem flat_out_neighbors {n : Nat} (source : Fin n → Fin n → Bool) (u : Fin n)
    (v : Fin (n*3)) (edge : adjacent source ((coordinates n).encode (u,2)) v=true) :
    v=(coordinates n).encode (u,1) ∨
      ∃ w, v=(coordinates n).encode (w,0) ∧ u≠w ∧ source u w=true := by
  change portAdjacent source ((coordinates n).decode ((coordinates n).encode (u,2)))
    ((coordinates n).decode v)=true at edge
  rw [(coordinates n).decode_encode] at edge
  rcases out_neighbors source u ((coordinates n).decode v) edge with inside | outside
  · exact Or.inl (by rw [← inside,(coordinates n).encode_decode])
  · obtain ⟨w,port,other,arc⟩ := outside
    exact Or.inr ⟨w,by rw [← port,(coordinates n).encode_decode],other,arc⟩

theorem port_ne {n : Nat} (u v : Fin n) (r s : Fin 3) (different : r≠s) :
    (coordinates n).encode (u,r)≠(coordinates n).encode (v,s) := by
  intro same
  exact different (congrArg Prod.snd ((coordinates n).encode_injective same))

theorem next_in {n : Nat} (i : Fin n) :
    next ((coordinates n).encode (i,0))=(coordinates n).encode (i,1) := by
  apply Fin.ext
  change (i.val*3+0+1)%(n*3)=i.val*3+1
  have bound := i.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem next_middle {n : Nat} (i : Fin n) :
    next ((coordinates n).encode (i,1))=(coordinates n).encode (i,2) := by
  apply Fin.ext
  change (i.val*3+1+1)%(n*3)=i.val*3+2
  have bound := i.isLt
  have small : i.val*3+1+1<n*3 := by omega
  rw [Nat.mod_eq_of_lt small]

theorem next_out {n : Nat} (i : Fin n) :
    next ((coordinates n).encode (i,2))=(coordinates n).encode (next i,0) := by
  apply Fin.ext
  change (i.val*3+2+1)%(n*3)=((i.val+1)%n)*3+0
  have bound := i.isLt
  by_cases before : i.val+1<n
  · have small : i.val*3+2+1<n*3 := by omega
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt before]
    omega
  · have last : i.val+1=n := by omega
    have endBlock : i.val*3+2+1=n*3 := by omega
    rw [endBlock,last,Nat.mod_self,Nat.mod_self]

def expanded {n : Nat} (p : Permutation n) : Permutation (n*3) :=
  ⟨fun i => (coordinates n).encode (p.val ((coordinates n).decode i).1,((coordinates n).decode i).2),by
    constructor
    · intro i j same
      have values := (coordinates n).encode_injective same
      have vertices := p.property.1 _ _ (congrArg Prod.fst values)
      have slots := congrArg Prod.snd values
      have decoded : (coordinates n).decode i=(coordinates n).decode j := Prod.ext vertices slots
      have decodedCodes := congrArg (coordinates n).encode decoded
      simpa only [(coordinates n).encode_decode] using decodedCodes
    · intro v
      obtain ⟨i,vertex⟩ := p.property.2 ((coordinates n).decode v).1
      refine ⟨(coordinates n).encode (i,((coordinates n).decode v).2),?_⟩
      simp only [(coordinates n).decode_encode,vertex,(coordinates n).encode_decode]⟩

theorem expanded_at {n : Nat} (p : Permutation n) (i : Fin n) (r : Fin 3) :
    (expanded p).val ((coordinates n).encode (i,r))=(coordinates n).encode (p.val i,r) := by
  simp only [expanded,(coordinates n).decode_encode]

theorem zero_port {n : Nat} (large : 2≤n) :
    (coordinates n).encode (zero n large,0)=zero (n*3) (by omega) := Fin.ext rfl

theorem first_port {n : Nat} (large : 2≤n) :
    (coordinates n).encode (zero n large,1)=first (n*3) (by omega) := Fin.ext rfl

theorem last_port {n : Nat} (large : 2≤n) :
    (coordinates n).encode (last n large,2)=last (n*3) (by omega) := by
  apply Fin.ext
  change (n-1)*3+2=n*3-1
  omega

theorem expanded_rooted {n : Nat} (large : 2≤n) (p : Permutation n) (rooted : Rooted large p.val) :
    Rooted (by omega) (expanded p).val := by
  change (expanded p).val (zero (n*3) (by omega))=zero (n*3) (by omega)
  rw [← zero_port large,expanded_at,rooted]

theorem expanded_oriented {n : Nat} (large : 2≤n) (p : Permutation n) (rooted : Rooted large p.val) :
    Oriented (by omega) (expanded p).val := by
  change ((expanded p).val (first (n*3) (by omega))).val<((expanded p).val (last (n*3) (by omega))).val
  rw [← first_port large,← last_port large,expanded_at,expanded_at,rooted]
  change 0*3+1<(p.val (last n large)).val*3+2
  omega

theorem expanded_traversal {n : Nat} (large : 2≤n) (source : Fin n → Fin n → Bool)
    (p : Permutation n) (valid : Traversal source p.val) :
    Traversal (adjacent source) (expanded p).val := by
  intro position
  have coordinate := (coordinates n).encode_decode position
  generalize decoded : (coordinates n).decode position=ir at coordinate
  rcases ir with ⟨i,r⟩
  rw [← coordinate]
  have bound := r.isLt
  by_cases atIn : r=0
  · rw [atIn,next_in,expanded_at,expanded_at,adjacent_ports]
    simp [portAdjacent,internal]
  · by_cases atMiddle : r=1
    · rw [atMiddle,next_middle,expanded_at,expanded_at,adjacent_ports]
      simp [portAdjacent,internal]
    · have atOut : r=2 := Fin.ext (by have := Fin.val_ne_iff.mpr atIn; have := Fin.val_ne_iff.mpr atMiddle; omega)
      rw [atOut,next_out,expanded_at,expanded_at,adjacent_ports]
      have different : p.val i≠p.val (next i) := by
        intro same
        exact next_ne large i (p.property.1 _ _ same).symm
      have edge := valid i
      simp [portAdjacent,crossing,different,edge]

end NPFormal.SplitPathGraph
