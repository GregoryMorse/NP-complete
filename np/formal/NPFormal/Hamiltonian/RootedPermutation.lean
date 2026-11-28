import NPFormal.HamiltonianMatrix
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RootedPermutation
open PermutationMatrix

/-- The root occupies label and position zero. Old labels and positions
    both shift by one. This codec does not inspect adjacency. -/
def Rooted (n : Nat) := {p : Permutation (n+1) // p.val 0=0}

def add {n : Nat} (p : Permutation n) : Rooted n := by
  let shift : Fin (n+1) → Fin (n+1) := Fin.cases 0 (fun i => (p.val i).succ)
  refine ⟨⟨shift,?_,?_⟩,rfl⟩
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · intro _
      rfl
    · intro h
      have h := congrArg Fin.val h
      change 0=(p.val b).val+1 at h
      omega
    · intro h
      have h := congrArg Fin.val h
      change (p.val a).val+1=0 at h
      omega
    · intro h
      have h := congrArg Fin.val h
      change (p.val a).val+1=(p.val b).val+1 at h
      have same : a=b := p.property.1 _ _ (Fin.ext (by omega))
      exact congrArg Fin.succ same
  · intro v
    refine Fin.cases ?_ (fun b => ?_) v
    · exact ⟨0,rfl⟩
    · obtain ⟨a,ha⟩ := p.property.2 b
      exact ⟨a.succ,congrArg Fin.succ ha⟩

theorem add_zero {n : Nat} (p : Permutation n) : (add p).val.val 0=0 := rfl

theorem add_succ {n : Nat} (p : Permutation n) (i : Fin n) :
    (add p).val.val i.succ=(p.val i).succ := rfl

def oldLabel {n : Nat} (v : Fin (n+1)) (nonroot : v≠0) : Fin n :=
  ⟨v.val-1,by
    have positive : 0<v.val := Nat.pos_of_ne_zero (fun h => nonroot (Fin.ext h))
    have bound := v.isLt
    omega⟩

theorem succ_oldLabel {n : Nat} (v : Fin (n+1)) (nonroot : v≠0) :
    (oldLabel v nonroot).succ=v := by
  apply Fin.ext
  have positive : 0<v.val := Nat.pos_of_ne_zero (fun h => nonroot (Fin.ext h))
  change v.val-1+1=v.val
  omega

theorem oldLabel_succ {n : Nat} (v : Fin n) (nonroot : v.succ≠0) :
    oldLabel v.succ nonroot=v := by
  apply Fin.ext
  change v.val+1-1=v.val
  omega

theorem succ_not_zero {n : Nat} (v : Fin n) : v.succ≠0 := by
  intro same
  have h := congrArg Fin.val same
  change v.val+1=0 at h
  omega

theorem tail_not_root {n : Nat} (p : Rooted n) (i : Fin n) : p.val.val i.succ≠0 :=
  fun hit => succ_not_zero i (p.val.property.1 _ _ (hit.trans p.property.symm))

def remove {n : Nat} (p : Rooted n) : Permutation n := by
  let tail : Fin n → Fin n := fun i => oldLabel (p.val.val i.succ) (tail_not_root p i)
  have shifted (i : Fin n) : (tail i).succ=p.val.val i.succ :=
    succ_oldLabel _ _
  refine ⟨tail,?_,?_⟩
  · intro i j same
    have hit := congrArg Fin.succ same
    rw [shifted,shifted] at hit
    have samePositions := p.val.property.1 _ _ hit
    have values := congrArg Fin.val samePositions
    apply Fin.ext
    change i.val+1=j.val+1 at values
    omega
  · intro v
    obtain ⟨i,hi⟩ := p.val.property.2 v.succ
    have nonzero : i≠0 := by
      intro root
      rw [root,p.property] at hi
      exact succ_not_zero v hi.symm
    refine ⟨oldLabel i nonzero,Fin.ext ?_⟩
    have shiftedHit : (tail (oldLabel i nonzero)).succ=v.succ :=
      (shifted (oldLabel i nonzero)).trans
        ((congrArg p.val.val (succ_oldLabel i nonzero)).trans hi)
    have h := congrArg Fin.val shiftedHit
    change (tail (oldLabel i nonzero)).val+1=v.val+1 at h
    omega

theorem remove_succ {n : Nat} (p : Rooted n) (i : Fin n) :
    ((remove p).val i).succ=p.val.val i.succ := succ_oldLabel _ (tail_not_root p i)

def witnesses (n : Nat) : WitnessEquiv (Permutation n) (Rooted n) where
  encode := add
  decode := remove
  decode_encode p := by
    apply Subtype.ext
    funext i
    have values := congrArg Fin.val (remove_succ (add p) i)
    change ((remove (add p)).val i).val+1=(p.val i).val+1 at values
    exact Fin.ext (by omega)
  encode_decode p := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact p.property.symm
    · exact remove_succ p j

end NPFormal.RootedPermutation
