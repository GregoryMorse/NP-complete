import WalkDispatch
import RawColorRank
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkSparseMinimum
open WalkWords WalkSingletonCNF

def cube (width : Nat) : CNF := ⟨width,[]⟩

def cubeCode (width : Nat) : WitnessEquiv (Fin (2^width)) (Solutions satProblem (cube width)) where
  encode i := ⟨(BitCodes.equivalence width).decode i,
    (PalomarBridge.satisfied_iff_all (cube width) _).mpr (by simp [cube])⟩
  decode w := (BitCodes.equivalence width).encode w.val
  decode_encode i := (BitCodes.equivalence width).encode_decode i
  encode_decode w := Subtype.ext ((BitCodes.equivalence width).decode_encode w.val)

theorem rows_of_ones (n : Nat) (digits : Fin n → Bool) (all : ∀ i,digits i=true) :
    UnsignedBoundClauses.rows n digits=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [UnsignedBoundClauses.rows,all,ih _ (fun i => all i.castSucc)]
    rfl

theorem rank_cube (width : Nat) : rankCNF (2^width)=cube width := by
  unfold rankCNF
  rw [RawColorRank.power_width]
  have all (i : Fin width) : TemplateBridge.world width (2^width-1) i=true := by
    simp [TemplateBridge.world,i.isLt]
  rw [UnsignedBoundClauses.bounded,rows_of_ones _ _ all]
  rfl

theorem rank_cube_narrow (width : Nat) : (narrow (2^width)).val=cube width := by
  unfold narrow
  rw [rank_cube]
  rfl

theorem decision (g : WalkWords.Instance) (k : g.minimum≤1) (positive : 0<g.n) :
    Nonempty (Solutions (boundedProblem false) g) ↔ Nonempty (Solutions satProblem WalkDispatch.truth) :=
  ⟨fun _ => ⟨(cubeCode 0).encode 0⟩,fun _ => ⟨singleton g k ⟨0,positive⟩⟩⟩

theorem strict_lower (g : WalkWords.Instance) (k : g.minimum≤1) (empty : ∀ a b,g.adjacent a b=false)
    (positive : 0<g.n) (target : CNF) (q : Nat) (strict : 1<q)
    (codec : WitnessEquiv (Solutions (boundedProblem false) g × Fin q) (Solutions satProblem target)) :
    (rankCNF g.n).n+1≤target.n := by
  let e := (WitnessEquiv.finProduct g.n q (by omega)).symm.trans
    (((vertices g k empty).symm.product (WitnessEquiv.refl (Fin q))).trans codec)
  have capacity := RawColorRank.rank_capacity _ target e.encode (fun _ _ same => e.encode_injective same)
  apply OrdinalBits.strict_width positive strict
  simpa only [Nat.mul_comm q g.n] using capacity

def twoCode (g : WalkWords.Instance) (k : g.minimum≤1) (empty : ∀ a b,g.adjacent a b=false)
    (width : Nat) (size : g.n=2^width) :
    WitnessEquiv (Solutions (boundedProblem false) g × Fin 2) (Solutions satProblem (cube (width+1))) :=
  (((vertices g k empty).product (WitnessEquiv.refl (Fin 2))).trans
    (WitnessEquiv.finProduct g.n 2 (by decide))).trans
      ((WitnessEquiv.finCast (by rw [size,Nat.pow_succ])).trans (cubeCode (width+1)))

theorem exact_at_power (g : WalkWords.Instance) (k : g.minimum≤1) (empty : ∀ a b,g.adjacent a b=false)
    (width : Nat) (size : g.n=2^width) (target : CNF)
    (codec : WitnessEquiv (Solutions (boundedProblem false) g) (Solutions satProblem target)) :
    rankCNF g.n=cube width ∧ width≤target.n := by
  have shape := (congrArg rankCNF size).trans (rank_cube width)
  have lower := exact_minimum g k empty target codec
  rw [shape] at lower
  exact ⟨shape,lower⟩

theorem strict_at_power (g : WalkWords.Instance) (k : g.minimum≤1) (empty : ∀ a b,g.adjacent a b=false)
    (width : Nat) (size : g.n=2^width) (target : CNF) (q : Nat) (strict : 1<q)
    (codec : WitnessEquiv (Solutions (boundedProblem false) g × Fin q) (Solutions satProblem target)) :
    width+1≤target.n := by
  have positive : 0<g.n := size.symm ▸ Nat.two_pow_pos width
  have lower := strict_lower g k empty positive target q strict codec
  rw [size,rank_cube] at lower
  exact lower

end NPFormal.WalkSparseMinimum
