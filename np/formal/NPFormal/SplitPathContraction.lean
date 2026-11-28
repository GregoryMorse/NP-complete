import NPFormal.SplitPathGraph
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.SplitPathContraction
open PermutationMatrix HamiltonianMatrix TraversalNeighbors SplitPathGraph

def Block {n : Nat} (p : Permutation (n*3)) (i u : Fin n) : Prop :=
  ∀ r : Fin 3, p.val ((coordinates n).encode (i,r))=(coordinates n).encode (u,r)

theorem block_of_three {n : Nat} (p : Permutation (n*3)) (i u : Fin n)
    (atIn : p.val ((coordinates n).encode (i,0))=(coordinates n).encode (u,0))
    (atMiddle : p.val ((coordinates n).encode (i,1))=(coordinates n).encode (u,1))
    (atOut : p.val ((coordinates n).encode (i,2))=(coordinates n).encode (u,2)) : Block p i u := by
  intro r
  by_cases hi : r=0
  · simpa only [hi] using atIn
  · by_cases hm : r=1
    · simpa only [hm] using atMiddle
    · have ho : r=2 := Fin.ext (by
        have := r.isLt
        have := Fin.val_ne_iff.mpr hi
        have := Fin.val_ne_iff.mpr hm
        omega)
      simpa only [ho] using atOut

theorem root_block {n : Nat} (large : 2≤n) (source : Fin n → Fin n → Bool)
    (p : Permutation (n*3)) (rooted : Rooted (by omega) p.val)
    (oriented : Oriented (by omega) p.val) (valid : Traversal (adjacent source) p.val) :
    Block p (zero n large) (zero n large) := by
  change p.val (zero (n*3) (by omega))=zero (n*3) (by omega) at rooted
  have root : p.val ((coordinates n).encode (zero n large,0))=(coordinates n).encode (zero n large,0) := by
    simpa only [zero_port large] using rooted
  have incident := forced_incidence (by omega : 3≤n*3) (adjacent source) (symmetric source) p valid
    ((coordinates n).encode (zero n large,1)) ((coordinates n).encode (zero n large,0))
    ((coordinates n).encode (zero n large,2)) (flat_middle_neighbors source (zero n large))
    (zero (n*3) (by omega)) (by simpa only [zero_port large] using root)
  rw [next_zero,previous_zero] at incident
  have atMiddle : p.val (first (n*3) (by omega))=(coordinates n).encode (zero n large,1) := by
    rcases incident with front | back
    · exact front
    · have orientation : (p.val (first (n*3) (by omega))).val<(p.val (last (n*3) (by omega))).val := oriented
      rw [back] at orientation
      change (p.val (first (n*3) (by omega))).val<1 at orientation
      have atZero : p.val (first (n*3) (by omega))=p.val (zero (n*3) (by omega)) := by
        rw [rooted]
        apply Fin.ext
        change (p.val (first (n*3) (by omega))).val=0
        omega
      have positions := congrArg Fin.val (p.property.1 _ _ atZero)
      change 1=0 at positions
      omega
  have edge := valid (first (n*3) (by omega))
  rw [atMiddle] at edge
  have outCases := flat_middle_neighbors source (zero n large) _ edge
  have atOut : p.val ((coordinates n).encode (zero n large,2))=(coordinates n).encode (zero n large,2) := by
    rw [← first_port large,next_middle] at outCases
    rcases outCases with back | front
    · have same := p.property.1 _ _ (back.trans root.symm)
      exact False.elim (port_ne (zero n large) (zero n large) 2 0 (by decide) same)
    · exact front
  exact block_of_three p _ _ root (by simpa only [first_port large] using atMiddle) atOut

theorem follow_block {n : Nat} (large : 2≤n) (source : Fin n → Fin n → Bool)
    (p : Permutation (n*3)) (valid : Traversal (adjacent source) p.val) (i u : Fin n)
    (block : Block p i u) : ∃ v, Block p (next i) v ∧ source u v=true := by
  have edge := valid ((coordinates n).encode (i,2))
  rw [next_out,block 2] at edge
  have outCases := flat_out_neighbors source u _ edge
  have external : ∃ v, p.val ((coordinates n).encode (next i,0))=(coordinates n).encode (v,0)
      ∧ u≠v ∧ source u v=true := by
    rcases outCases with inside | outside
    · have same := p.property.1 _ _ (inside.trans (block 1).symm)
      exact False.elim (port_ne (next i) i 0 1 (by decide) same)
    · exact outside
  obtain ⟨v,atIn,_,arc⟩ := external
  have previousOut : previous ((coordinates n).encode (next i,0))=(coordinates n).encode (i,2) := by
    rw [← next_out,previous_next (by omega)]
  have previousOther : p.val (previous ((coordinates n).encode (next i,0)))≠(coordinates n).encode (v,1) := by
    rw [previousOut,block 2]
    exact port_ne u v 2 1 (by decide)
  have atMiddle := forced_forward (by omega : 3≤n*3) (adjacent source) (symmetric source) p valid
    ((coordinates n).encode (v,1)) ((coordinates n).encode (v,0)) ((coordinates n).encode (v,2))
    (flat_middle_neighbors source v) ((coordinates n).encode (next i,0)) atIn previousOther
  rw [next_in] at atMiddle
  have middleEdge := valid ((coordinates n).encode (next i,1))
  rw [next_middle,atMiddle] at middleEdge
  have middleCases := flat_middle_neighbors source v _ middleEdge
  have atOut : p.val ((coordinates n).encode (next i,2))=(coordinates n).encode (v,2) := by
    rcases middleCases with back | front
    · have same := p.property.1 _ _ (back.trans atIn.symm)
      exact False.elim (port_ne (next i) (next i) 2 0 (by decide) same)
    · exact front
  exact ⟨v,block_of_three p _ _ atIn atMiddle atOut,arc⟩

theorem blocks_exist {n : Nat} (large : 2≤n) (source : Fin n → Fin n → Bool)
    (p : Permutation (n*3)) (rooted : Rooted (by omega) p.val)
    (oriented : Oriented (by omega) p.val) (valid : Traversal (adjacent source) p.val) :
    ∀ i, ∃ u, Block p i u := by
  have build : ∀ k : Nat, (bound : k<n) → ∃ u, Block p ⟨k,bound⟩ u := by
    intro k
    induction k with
    | zero =>
      intro bound
      exact ⟨zero n large,by simpa only [zero] using root_block large source p rooted oriented valid⟩
    | succ k induction =>
      intro bound
      have earlier : k<n := by omega
      obtain ⟨u,block⟩ := induction earlier
      obtain ⟨v,following,_⟩ := follow_block large source p valid ⟨k,earlier⟩ u block
      have nextPosition : next (⟨k,earlier⟩ : Fin n)=⟨k+1,bound⟩ :=
        Fin.ext (Nat.mod_eq_of_lt bound)
      exact ⟨v,by simpa only [nextPosition] using following⟩
  intro i
  exact build i.val i.isLt

def contractOrder {n : Nat} (p : Permutation (n*3)) (i : Fin n) : Fin n :=
  ((coordinates n).decode (p.val ((coordinates n).encode (i,0)))).1

theorem order_of_block {n : Nat} (p : Permutation (n*3)) (i u : Fin n) (block : Block p i u) :
    contractOrder p i=u := by
  simp only [contractOrder,block 0,(coordinates n).decode_encode]

theorem all_blocks {n : Nat} (large : 2≤n) (source : Fin n → Fin n → Bool)
    (p : Permutation (n*3)) (rooted : Rooted (by omega) p.val)
    (oriented : Oriented (by omega) p.val) (valid : Traversal (adjacent source) p.val) :
    ∀ i, Block p i (contractOrder p i) := by
  intro i
  obtain ⟨u,block⟩ := blocks_exist large source p rooted oriented valid i
  rw [order_of_block p i u block]
  exact block

def contracted {n : Nat} (p : Permutation (n*3)) (blocks : ∀ i, Block p i (contractOrder p i)) :
    Permutation n :=
  ⟨contractOrder p,by
    constructor
    · intro i j same
      have images : p.val ((coordinates n).encode (i,0))=p.val ((coordinates n).encode (j,0)) := by
        rw [blocks i 0,blocks j 0,same]
      have positions := (coordinates n).encode_injective (p.property.1 _ _ images)
      exact congrArg Prod.fst positions
    · intro v
      obtain ⟨q,image⟩ := p.property.2 ((coordinates n).encode (v,0))
      let coordinate := (coordinates n).decode q
      have block := blocks coordinate.1 coordinate.2
      change p.val ((coordinates n).encode ((coordinates n).decode q))=
        (coordinates n).encode (contractOrder p coordinate.1,coordinate.2) at block
      rw [(coordinates n).encode_decode,image] at block
      have vertices := congrArg Prod.fst ((coordinates n).encode_injective block)
      exact ⟨coordinate.1,vertices.symm⟩⟩

theorem reconstructed {n : Nat} (p : Permutation (n*3))
    (blocks : ∀ i, Block p i (contractOrder p i)) : expanded (contracted p blocks)=p := by
  apply Subtype.ext
  funext q
  have block := blocks ((coordinates n).decode q).1 ((coordinates n).decode q).2
  change p.val ((coordinates n).encode ((coordinates n).decode q))=
    (coordinates n).encode (contractOrder p ((coordinates n).decode q).1,((coordinates n).decode q).2) at block
  rw [(coordinates n).encode_decode] at block
  exact block.symm

theorem expanded_order {n : Nat} (p : Permutation n) (i : Fin n) : contractOrder (expanded p) i=p.val i := by
  simp only [contractOrder,expanded_at,(coordinates n).decode_encode]

theorem expanded_blocks {n : Nat} (p : Permutation n) :
    ∀ i, Block (expanded p) i (contractOrder (expanded p) i) := by
  intro i r
  rw [expanded_order,expanded_at]

theorem contracted_expansion {n : Nat} (p : Permutation n)
    (blocks : ∀ i, Block (expanded p) i (contractOrder (expanded p) i)) :
    contracted (expanded p) blocks=p := by
  apply Subtype.ext
  funext i
  exact expanded_order p i

theorem contracted_rooted {n : Nat} (large : 2≤n) (p : Permutation (n*3))
    (blocks : ∀ i, Block p i (contractOrder p i)) (rooted : Rooted (by omega) p.val) :
    Rooted large (contracted p blocks).val := by
  change ((coordinates n).decode (p.val ((coordinates n).encode (zero n large,0)))).1=zero n large
  rw [zero_port large,rooted,← zero_port large,(coordinates n).decode_encode]

theorem contracted_traversal {n : Nat} (large : 2≤n) (source : Fin n → Fin n → Bool)
    (p : Permutation (n*3)) (blocks : ∀ i, Block p i (contractOrder p i))
    (valid : Traversal (adjacent source) p.val) : Traversal source (contracted p blocks).val := by
  intro i
  obtain ⟨v,block,arc⟩ := follow_block large source p valid i (contractOrder p i) (blocks i)
  change source (contractOrder p i) (contractOrder p (next i))=true
  rw [order_of_block p (next i) v block]
  exact arc

end NPFormal.SplitPathContraction
