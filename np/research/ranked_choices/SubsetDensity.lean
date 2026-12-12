import NPFormal.Numeric.LowTargetCounts
import NPFormal.Numeric.BooleanBranches
import NPFormal.BitCodes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SubsetDensity
open PartitionCore (weight)
open CountCubes (count)

def models {n : Nat} (a : Fin n → Nat) (t : Nat) : Nat :=
  count (fun w => decide (weight a w=t))

theorem branch {n : Nat} (a : Fin (n+1) → Nat) (t : Nat) :
    models a t=models (fun i : Fin n => a i.succ) t+
      if a 0≤t then models (fun i : Fin n => a i.succ) (t-a 0) else 0 := by
  unfold models
  rw [BooleanBranches.count_head]
  have no : (fun w : Fin n → Bool => decide (weight a (Fin.cases false w)=t))=
      (fun w => decide (weight (fun i : Fin n => a i.succ) w=t)) := by
    funext w
    rw [PartitionCore.weight_cons]
    simp
  rw [no]
  by_cases fits : a 0≤t
  · rw [ite_eq_left fits]
    congr 1
    apply congrArg count
    funext w
    apply Bool.eq_iff_iff.mpr
    rw [PartitionCore.weight_cons]
    simp only [decide_eq_true_eq,ite_true]
    omega
  · rw [ite_eq_right fits]
    congr 1
    apply (BooleanBranches.count_zero_iff _).mpr
    intro w live
    have eq := of_decide_eq_true live
    rw [PartitionCore.weight_cons] at eq
    simp only [ite_true] at eq
    omega

theorem strip_zeros {n : Nat} (a : Fin n → Nat) :
    ∃ (m z : Nat) (u : Fin m → Nat), m+z=n ∧ (∀ i,0<u i) ∧
      ∀ t,models a t=models u t*2^z := by
  induction n with
  | zero => exact ⟨0,0,a,rfl,fun i => Fin.elim0 i,fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨m,z,u,size,pos,counts⟩ := ih (fun i => a i.succ)
    by_cases zero : a 0=0
    · refine ⟨m,z+1,u,by omega,pos,fun t => ?_⟩
      rw [branch,zero,ite_eq_left (Nat.zero_le _),Nat.sub_zero,counts,Nat.pow_succ,← Nat.mul_assoc]
      omega
    · let v : Fin (m+1) → Nat := Fin.cases (a 0) u
      refine ⟨m+1,z,v,by omega,Fin.cases (by change 0<a 0; omega) pos,fun t => ?_⟩
      rw [branch,branch]
      change models (fun i : Fin n => a i.succ) t+
        (if a 0≤t then models (fun i : Fin n => a i.succ) (t-a 0) else 0)=
          (models u t+(if a 0≤t then models u (t-a 0) else 0))*2^z
      by_cases fits : a 0≤t <;> simp [fits,counts,Nat.add_mul]

/-- The chains are (0,1,3,7), (2,6) and (4,5), using little-endian masks. -/
def chain (i : Fin 8) : Fin 3 :=
  if i.val=2 ∨ i.val=6 then 1 else if i.val=4 ∨ i.val=5 then 2 else 0

theorem chain_order : ∀ i j : Fin 8, i.val≤j.val → chain i=chain j →
    ∀ k : Fin 3, ((BitCodes.equivalence 3).decode i) k=true →
      ((BitCodes.equivalence 3).decode j) k=true := by decide +kernel

theorem three (a : Fin 3 → Nat) (positive : ∀ i,0<a i) (t : Nat) : models a t≤3 := by
  let e := BitCodes.equivalence 3
  apply LowTargetCounts.count_injection _ (fun w => chain (e.encode w.val))
  intro u v same
  have ordered (x y : {w : Fin 3 → Bool // decide (weight a w=t)=true})
      (le : (e.encode x.val).val≤(e.encode y.val).val)
      (color : chain (e.encode x.val)=chain (e.encode y.val)) : x=y := by
    apply Subtype.ext
    apply Classical.byContradiction
    intro diff
    have sub := chain_order (e.encode x.val) (e.encode y.val) le color
    change (∀ k, e.decode (e.encode x.val) k=true → e.decode (e.encode y.val) k=true) at sub
    rw [e.decode_encode,e.decode_encode] at sub
    have less := PositiveSubsetOrder.weight_lt a positive x.val y.val sub diff
    have hx := of_decide_eq_true x.property
    have hy := of_decide_eq_true y.property
    omega
  rcases Nat.le_total (e.encode u.val).val (e.encode v.val).val with h | h
  · exact ordered u v h same
  · exact (ordered v u h same.symm).symm

theorem positive_density (k : Nat) (a : Fin (3+k) → Nat) (positive : ∀ i,0<a i) (t : Nat) :
    models a t≤3*2^k := by
  induction k generalizing t with
  | zero => exact three a positive t
  | succ k ih =>
    have each := ih (fun i : Fin (3+k) => a i.succ) (fun i => positive i.succ)
    rw [branch,Nat.pow_succ]
    split
    · exact Nat.le_trans (Nat.add_le_add (each t) (each (t-a 0))) (by omega)
    · exact Nat.le_trans (each t) (by omega)

theorem density {n : Nat} (a : Fin n → Nat) (t : Nat) (live : 0<models a t)
    (divides : 15∣models a t) : models a t≤3*2^(n-3) := by
  obtain ⟨m,z,u,sum,pos,factor⟩ := strip_zeros a
  rw [factor] at live divides ⊢
  have cop : Nat.Coprime 15 (2^z) := (by decide : Nat.Coprime 15 2).pow_right z
  have many := cop.dvd_of_dvd_mul_right divides
  have bound : models u t≤2^m := CountCubes.count_le _
  have p : 0<models u t := Nat.pos_of_ne_zero (fun h => by simp [h] at live)
  have atLeast := Nat.le_of_dvd p many
  have enough : 3≤m := by
    apply Nat.le_of_not_gt
    intro small
    have few := Nat.pow_le_pow_right (by decide : 1≤(2 : Nat)) (show m≤2 by omega)
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le enough
  have room := Nat.mul_le_mul_right (2^z) (positive_density k u pos t)
  rw [show n-3=k+z by omega,Nat.pow_add,← Nat.mul_assoc]
  exact room

end NPFormal.SubsetDensity
