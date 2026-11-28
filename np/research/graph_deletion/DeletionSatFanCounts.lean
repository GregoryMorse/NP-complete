import DeletionSatFanOptimum
import DeletionFanProduct
import NPFormal.PrivateBlocks
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionSatFanCounts
open DeletionFan (Mode)
open DeletionFanCells (Mark)
open DeletionFanProduct (FanWords)
open DeletionPortSwitches (Islands)
open DeletionSatSource (Live coreWitnesses)
open DeletionSatPortOptimum (Widths layout Budget ThinCount)

def tagIndex {n : Nat} {g : DeletionFan.Fan n} (b : Islands g) (radix : Nat) (positive : 0<radix) :
    WitnessEquiv (Mark b → Fin radix) (Fin (radix^SupportCompression.size b.marked)) :=
  let count := SupportCompression.size b.marked
  let idx := (SupportCompression.selected b.marked).index
  let changeOrder : WitnessEquiv (Mark b → Fin radix) (Fin count → Fin radix) := {
    encode tags i := tags (idx.decode i)
    decode tags i := tags (idx.encode i)
    decode_encode tags := by funext i; exact congrArg tags (idx.decode_encode i)
    encode_decode tags := by funext i; exact congrArg tags (idx.encode_decode i)
  }
  changeOrder.trans ((PrivateBlocks.code count (fun _ => radix) (fun _ => positive)).trans
    (WitnessEquiv.finCast (PrivateBlocks.product_constant count radix)))

def indexed {n q : Nat} {g : DeletionFan.Fan n} {b : Islands g} (c : DeletionPortProduct.Certificate g b q)
    (mode : Mode) :
    WitnessEquiv (FanWords g mode (n-q) × Fin (2^SupportCompression.size b.marked))
      (DeletionPortProduct.Cover g q × Fin (3^SupportCompression.size b.marked)) :=
  let expand := (WitnessEquiv.refl (FanWords g mode (n-q))).product (tagIndex b 2 (by decide)).symm
  let finish := (WitnessEquiv.refl (DeletionPortProduct.Cover g q)).product (tagIndex b 3 (by decide))
  expand.trans ((DeletionFanProduct.witnesses c mode).trans finish)

def coreForWidth (p : CNF) (live : Live p) (width : Widths p) :
    WitnessEquiv (Solutions satProblem p)
      (DeletionPortProduct.Cover (layout p width) (TableIncidence.order (DeletionSatSource.Tables p))) :=
  coreWitnesses p live

def witnesses (p : CNF) (live : Live p) (width : Widths p) (positive : ∀ i,1≤width i) (mode : Mode) :=
  let b := DeletionSatPortOptimum.islands p width
  let counted := indexed (b:=b) (DeletionSatPortOptimum.certificate p live width positive) mode
  let output := (coreForWidth p live width).symm.product
    (WitnessEquiv.refl (Fin (3^SupportCompression.size b.marked)))
  counted.trans output

theorem count_law (p : CNF) (live : Live p) (width : Widths p) (positive : ∀ i,1≤width i) (mode : Mode)
    [BEq (Solutions satProblem p)] [LawfulBEq (Solutions satProblem p)]
    (source : Enumeration (Solutions satProblem p)) (target : Enumeration (FanWords (layout p width) mode (Budget p))) :
    target.values.length * 2^ThinCount p width=source.values.length * 3^ThinCount p width := by
  let count := SupportCompression.size (DeletionSatPortOptimum.islands p width).marked
  have counts := witness_count_eq (witnesses p live width positive mode)
    (target.product (finEnumeration (2^count))) (source.product (finEnumeration (3^count)))
  change target.values.length * 2^count=source.values.length * 3^count
  simpa [Enumeration.product_length,finEnumeration] using counts

theorem recover_count (p : CNF) (live : Live p) (width : Widths p) (positive : ∀ i,1≤width i) (mode : Mode)
    [BEq (Solutions satProblem p)] [LawfulBEq (Solutions satProblem p)]
    (source : Enumeration (Solutions satProblem p)) (target : Enumeration (FanWords (layout p width) mode (Budget p))) :
    (target.values.length * 2^ThinCount p width) / 3^ThinCount p width=source.values.length := by
  rw [count_law p live width positive mode source target]
  exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide))

theorem three_power_odd (k : Nat) : 3^k % 2=1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

/-- A thin pair on a positive instance rules out every integer fiber
    divisor. The rational identity still recovers the exact source count. -/
theorem no_integer_factor (source target thin : Nat) (nonzero : 0<source) (hasThin : 0<thin)
    (law : target * 2^thin=source * 3^thin) : ¬∃ k,target=source*k := by
  rintro ⟨k,factor⟩
  rw [factor,Nat.mul_assoc] at law
  have necessary := Nat.eq_of_mul_eq_mul_left nonzero law
  have even : 2^thin % 2=0 := by
    cases thin with
    | zero => omega
    | succ _ => rw [Nat.pow_succ,Nat.mul_mod]; simp
  have parity := congrArg (fun value : Nat => value % 2) necessary
  change (k * 2^thin) % 2=3^thin % 2 at parity
  rw [Nat.mul_mod,even,three_power_odd] at parity
  simp at parity

end NPFormal.DeletionSatFanCounts
