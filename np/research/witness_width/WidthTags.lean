import WidthAdapters
import CNFIndependentTag
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.WitnessWidth
open BinaryILP NumericILP

/-- A last bit contributes exactly two completions, including at width zero. -/
def lastDigit {n : Nat} (old : (Fin n → Bool) → Prop) (add : (Fin (n+1) → Bool) → Prop)
    (test : ∀ w,add w ↔ old (fun i => w i.castSucc)) :
    WitnessEquiv {w // add w} ({w // old w} × Fin 2) :=
  ((CanonicalColumns.appendBit n).symm.restrict add (fun w => old w.2) test).trans
    { encode w := (⟨w.val.2,w.property⟩,WitnessEquiv.boolFin.encode w.val.1)
      decode w := ⟨(WitnessEquiv.boolFin.decode w.2,w.1.val),w.1.property⟩
      decode_encode _ := Subtype.ext (Prod.ext (WitnessEquiv.boolFin.decode_encode _) rfl)
      encode_decode _ := Prod.ext (Subtype.ext rfl) (WitnessEquiv.boolFin.encode_decode _) }

def pad {n : Nat} (row : Row n) : Row (n+1) :=
  ⟨Fin.lastCases 0 row.coefficient,row.rhs⟩

def padILP (p : BinaryILP.Instance) := pack (p.n+1) (p.rows.map pad)

theorem padded_lhs {n : Nat} (r : Row n) (w : Fin (n+1) → Bool) :
    (pad r).lhs w = r.lhs (fun i => w i.castSucc) := by
  simp [Row.lhs,IntegerSums.dot,IntegerSums.total,pad,List.finRange_succ_last,Function.comp_def]

theorem padded_valid (p : BinaryILP.Instance) (w : Fin (p.n+1) → Bool) :
    BinaryILP.accepts (padILP p) w ↔ BinaryILP.accepts p (fun i => w i.castSucc) := by
  erw [accepts_iff (padILP p) w,accepts_iff p]
  change (∀ r ∈ p.rows.map pad,r.lhs w≤r.rhs) ↔ _
  constructor
  · intro h r hr
    rw [← padded_lhs]
    exact h _ (List.mem_map_of_mem hr)
  · intro h r hr
    obtain ⟨old,m,rfl⟩ := List.mem_map.mp hr
    rw [padded_lhs]
    exact h old m

def ilpTag : Plan ilp ilp 1 where
  reduction := {
    map := padILP
    factor _ := 2
    positive _ := by decide
    witnesses p := lastDigit (BinaryILP.accepts p) (BinaryILP.accepts (padILP p)) (padded_valid p) }
  factor _ := rfl
  upper _ := Nat.le_refl _

def padSum (p : SumInstance) : SumInstance where
  n := p.n+1
  items := Fin.lastCases 0 p.items
  target := p.target
  itemBits := p.itemBits
  targetBits := p.targetBits
  itemBitsPositive := p.itemBitsPositive
  targetBitsPositive := p.targetBitsPositive
  itemsFit i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Nat.two_pow_pos]
    · simpa using p.itemsFit j
  targetFits := p.targetFits

theorem padded_sum (p : SumInstance) (w : Fin (p.n+1) → Bool) :
    sumTruth (padSum p) w=true ↔ sumTruth p (fun i => w i.castSucc)=true := by
  simp [sumTruth,padSum,LinearPairs.naturalValue,List.finRange_succ_last,Function.comp_def]
  exact decide_eq_true_iff.symm

def sumTag : Plan sum sum 1 where
  reduction := {
    map := padSum
    factor _ := 2
    positive _ := by decide
    witnesses p := lastDigit (fun w => sumTruth p w=true) (fun w => sumTruth (padSum p) w=true)
      (padded_sum p) }
  factor _ := rfl
  upper _ := Nat.le_refl _

def cnfTag : Plan cnf cnf 1 where
  reduction := {
    map := CNFIndependentTag.emit
    factor _ := 2
    positive _ := by decide
    witnesses p := (CNFIndependentTag.lift p (WitnessEquiv.refl _)).symm.trans
      ((WitnessEquiv.refl _).product WitnessEquiv.boolFin) }
  factor _ := rfl
  upper _ := Nat.le_refl _

/-- Tagging the output of a zero-growth ILP compiler preserves the
unrestricted worst-case optimum for strict integer count recovery. -/
theorem strict_ilp {s : Space} (full : s.Saturated) (a : Plan s ilp 0) :
    (a.thenDo ilpTag).Optimal :=
  (a.thenDo ilpTag).optimal full

end NPFormal.WitnessWidth
