import RawColorCNF
import RankedCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RawColorRank
open RawColorWords

def colors (p : Instance) (empty : RawColorCNF.edges p=[]) :
    WitnessEquiv (Solutions problem p) (Fin p.graph.n → Fin p.palette) where
  encode w i := ⟨w.val i,w.property.1 i⟩
  decode w := ⟨fun i => (w i).val,fun i => (w i).isLt,fun a b order adj => by
    have member := (RawColorCNF.mem_edges p a b).mpr ⟨order,adj⟩
    rw [empty] at member
    exact False.elim (List.not_mem_nil member)⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def lastDigit (n k : Nat) : WitnessEquiv (Fin (n+1) → Fin k) (Fin k × (Fin n → Fin k)) where
  encode w := (w (Fin.last n),fun i => w i.castSucc)
  decode w := Fin.lastCases w.1 w.2
  decode_encode w := by funext i; exact Fin.lastCases (by simp) (fun _ => by simp) i
  encode_decode w := by simp

/-- Ordinary positional rank with vertex zero as the least significant digit. -/
def rank (k : Nat) (positive : 0<k) : (n : Nat) → WitnessEquiv (Fin n → Fin k) (Fin (k^n))
  | 0 => {
    encode _ := ⟨0,by simp⟩
    decode _ := Fin.elim0
    decode_encode _ := funext (fun i => Fin.elim0 i)
    encode_decode i := Fin.ext (by
      have fit : i.val<1 := by simpa only [Nat.pow_zero] using i.isLt
      change 0=i.val
      omega) }
  | n+1 => (lastDigit n k).trans
    (((WitnessEquiv.refl (Fin k)).product (rank k positive n)).trans
      ((WitnessEquiv.finProduct k (k^n) (Nat.pow_pos positive)).trans
        (WitnessEquiv.finCast (by rw [Nat.pow_succ,Nat.mul_comm]))))

theorem rank_value (k : Nat) (positive : 0<k) (n : Nat) (w : Fin (n+1) → Fin k) :
    ((rank k positive (n+1)).encode w).val =
      (w (Fin.last n)).val*k^n + ((rank k positive n).encode (fun i => w i.castSucc)).val := by
  simp only [rank,WitnessEquiv.trans,WitnessEquiv.product,WitnessEquiv.refl,lastDigit,
    WitnessEquiv.finProduct,LaminarRadix.cast_encode_value,id_eq]

def sourceRank (p : Instance) (positive : 0<p.palette) (empty : RawColorCNF.edges p=[]) :
    WitnessEquiv (Solutions problem p) (Fin (p.palette^p.graph.n)) :=
  (colors p empty).trans (rank p.palette positive p.graph.n)

def exact (p : Instance) (positive : 0<p.palette) (empty : RawColorCNF.edges p=[]) :
    WitnessEquiv (Solutions problem p) (Solutions satProblem (RankedCNF.emit (p.palette^p.graph.n))) :=
  (sourceRank p positive empty).trans (RankedCNF.exactCode _)

def tagged (p : Instance) (positive : 0<p.palette) (empty : RawColorCNF.edges p=[])
    (q : Nat) (someTag : 0<q) :
    WitnessEquiv (Solutions problem p × Fin q) (Solutions satProblem (RankedCNF.emit ((p.palette^p.graph.n)*q))) :=
  ((sourceRank p positive empty).product (WitnessEquiv.refl _)).trans (RankedCNF.taggedCode _ _ someTag)

theorem rank_capacity (m : Nat) (f : CNF) (w : Fin m → Solutions satProblem f)
    (injective : Function.Injective w) : m≤2^f.n := by
  let codes := BitCodes.equivalence f.n
  exact FiniteGraphCounts.retained_vertices (fun i => codes.encode (w i).val) (fun _ _ same => by
    apply injective
    exact Subtype.ext (codes.encode_injective same))

theorem exact_lower (p : Instance) (positive : 0<p.palette) (empty : RawColorCNF.edges p=[])
    (f : CNF) (codec : WitnessEquiv (Solutions problem p) (Solutions satProblem f)) :
    OrdinalBits.width (p.palette^p.graph.n)≤f.n := by
  let map := (sourceRank p positive empty).symm.trans codec
  exact (OrdinalBits.width_le_iff _ _).mpr (rank_capacity _ f map.encode (fun _ _ same => map.encode_injective same))

theorem tagged_lower (p : Instance) (positive : 0<p.palette) (empty : RawColorCNF.edges p=[])
    (f : CNF) (q : Nat) (strict : 1<q)
    (codec : WitnessEquiv (Solutions problem p × Fin q) (Solutions satProblem f)) :
    OrdinalBits.width (p.palette^p.graph.n)+1≤f.n := by
  let map := (WitnessEquiv.finProduct (p.palette^p.graph.n) q (show 0<q by omega)).symm.trans
    (((sourceRank p positive empty).symm.product (WitnessEquiv.refl (Fin q))).trans codec)
  have fits := rank_capacity _ f map.encode (fun _ _ same => map.encode_injective same)
  apply OrdinalBits.strict_width (Nat.pow_pos positive) strict
  simpa only [Nat.mul_comm q] using fits

theorem double_width (count : Nat) (positive : 0<count) :
    OrdinalBits.width (count*2)=OrdinalBits.width count+1 := by
  apply Nat.le_antisymm
  · apply (OrdinalBits.width_le_iff _ _).mpr
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right 2 (OrdinalBits.fits _)
  · apply OrdinalBits.strict_width positive (by decide : 1<2)
    simpa only [Nat.mul_comm 2] using OrdinalBits.fits (count*2)

theorem power_width (n : Nat) : OrdinalBits.width (2^n)=n := by
  exact Nat.le_antisymm ((OrdinalBits.width_le_iff _ _).mpr (Nat.le_refl _))
    ((Nat.pow_le_pow_iff_right (by decide : 1<(2 : Nat))).mp (OrdinalBits.fits _))

theorem full_cutoff (n : Nat) : RankedCNF.cutoffRows n (2^n-1)=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have power := Nat.two_pow_pos n
    have large : ¬2^(n+1)-1<2^n := by rw [Nat.pow_succ]; omega
    have low : 2^(n+1)-1-2^n=2^n-1 := by rw [Nat.pow_succ]; omega
    rw [RankedCNF.cutoffRows,ite_eq_right large,low,ih]
    rfl

theorem power_cube (n : Nat) :
    (RankedCNF.emit (2^n)).n=n ∧ (RankedCNF.emit (2^n)).clauses=[] := by
  constructor
  · exact power_width n
  · unfold RankedCNF.emit RankedCNF.rows
    rw [ite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos n))]
    have empty : RankedCNF.cutoffRows (OrdinalBits.width (2^n)) (2^n-1)=[] := by
      rw [power_width,full_cutoff]
    rw [empty]
    rfl

end NPFormal.RawColorRank
