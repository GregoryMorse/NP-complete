import NPFormal.Hamiltonian.RootedPermutation

namespace NPFormal.LastPermutation

open PermutationMatrix

abbrev FixedLast (n : Nat) :=
  {p : Permutation (n+1) // p.val (Fin.last n) = Fin.last n}

/-- Reflect both vertex labels and positions in the finite order. -/
def reflect {n : Nat} (p : Permutation n) : Permutation n := by
  let word := fun i : Fin n => (p.val i.rev).rev
  refine ⟨word, ?_, ?_⟩
  · intro i j same
    have labels : p.val i.rev = p.val j.rev := by
      simpa only [word, Fin.rev_rev] using congrArg Fin.rev same
    have positions := p.property.1 _ _ labels
    simpa only [Fin.rev_rev] using congrArg Fin.rev positions
  · intro v
    obtain ⟨i, hit⟩ := p.property.2 v.rev
    exact ⟨i.rev, by simp only [word, Fin.rev_rev, hit]⟩

theorem reflect_twice {n : Nat} (p : Permutation n) : reflect (reflect p) = p := by
  apply Subtype.ext
  funext i
  change ((p.val i.rev.rev).rev).rev = p.val i
  simp only [Fin.rev_rev]

private def reflectEquiv (n : Nat) : WitnessEquiv (Permutation n) (Permutation n) :=
  ⟨reflect, reflect, reflect_twice, reflect_twice⟩

private def rootEquiv (n : Nat) : WitnessEquiv (RootedPermutation.Rooted n) (FixedLast n) where
  encode p := ⟨reflect p.val, by
    change (p.val.val (Fin.last n).rev).rev = Fin.last n
    simp [p.property]⟩
  decode p := ⟨reflect p.val, by
    change (p.val.val (0 : Fin (n+1)).rev).rev = 0
    simp [p.property]⟩
  decode_encode p := Subtype.ext (reflect_twice p.val)
  encode_decode p := Subtype.ext (reflect_twice p.val)

/-- Specialize the existing fixed-first equivalence by reflecting both orders. -/
def witnesses (n : Nat) : WitnessEquiv (Permutation n) (FixedLast n) :=
  ((reflectEquiv n).trans (RootedPermutation.witnesses n)).trans (rootEquiv n)

theorem encode_cast {n : Nat} (p : Permutation n) (i : Fin n) :
    ((witnesses n).encode p).val.val i.castSucc = (p.val i).castSucc := by
  change ((RootedPermutation.add (reflect p)).val.val i.castSucc.rev).rev = (p.val i).castSucc
  rw [Fin.rev_castSucc, RootedPermutation.add_succ, Fin.rev_succ]
  change ((p.val i.rev.rev).rev.rev).castSucc = (p.val i).castSucc
  simp only [Fin.rev_rev]

theorem decode_cast {n : Nat} (p : FixedLast n) (i : Fin n) :
    (((witnesses n).decode p).val i).castSucc = p.val.val i.castSucc :=
  (encode_cast ((witnesses n).decode p) i).symm.trans
    (congrArg (fun w : FixedLast n => w.val.val i.castSucc) ((witnesses n).encode_decode p))

end NPFormal.LastPermutation
