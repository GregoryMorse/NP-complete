import GridWitnesses
import ForwardBlocks
import NPFormal.FiniteCNFSlices
import Init.Data.Nat.Sqrt.Lemmas
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GridLocal
open GadgetSubstitution ForwardBlocks

structure Shape (k : Nat) where
  r : Nat
  s : Nat
  cover : k≤(r+2)*(s+2)

def balanced (k : Nat) (long : 3<k) : Shape k := by
  let side := (k-1).sqrt+1
  have base : k≤side*side := by
    have h : k-1<side*side := Nat.lt_succ_sqrt (k-1)
    omega
  have enough : 2≤side := by
    by_cases enough : 2≤side
    · exact enough
    · have one : side=1 := by unfold side at *; omega
      rw [one] at base
      omega
  by_cases narrow : 2<side ∧ k≤side*(side-1)
  · exact ⟨side-2,side-3,by
      rw [show side-2+2=side by omega,show side-3+2=side-1 by omega]
      exact narrow.2⟩
  · exact ⟨side-2,side-2,by rw [show side-2+2=side by omega]; exact base⟩

abbrev helperCount (r s : Nat) := ((r+2)+r)+((s+2)+s)

private def packAxis (m : Nat) := FiniteCNFSlices.variables (m+2) m

private def axisPair (r s : Nat) : WitnessEquiv (Sum (AxisRows.Variable r) (AxisRows.Variable s))
    (Sum (Fin ((r+2)+r)) (Fin ((s+2)+s))) where
  encode := Sum.map (packAxis r).encode (packAxis s).encode
  decode := Sum.map (packAxis r).decode (packAxis s).decode
  decode_encode x := by cases x <;> simp [Sum.map,WitnessEquiv.decode_encode]
  encode_decode x := by cases x <;> simp [Sum.map,WitnessEquiv.encode_decode]

def helperCode (r s : Nat) : WitnessEquiv (Sum (AxisRows.Variable r) (AxisRows.Variable s))
    (Fin (helperCount r s)) := (axisPair r s).trans (FiniteCNFSlices.variables _ _)

def rename {k r s : Nat} : GridRows.Variable k r s → Signed (Sum (Fin k) (Fin (helperCount r s))) :=
  fun v => ⟨Sum.map id (helperCode r s).encode v,true⟩

def grid (k r s : Nat) (first : Bool) : Block k :=
  ⟨helperCount r s,substitute rename (GridRows.rows k r s first)⟩

def attach {k r s : Nat} (b : Fin k → Bool) (y : Fin (helperCount r s) → Bool) : GridRows.Variable k r s → Bool :=
  Sum.elim b (fun h => y ((helperCode r s).encode h))

theorem attached {k r s : Nat} (b : Fin k → Bool) (y : Fin (helperCount r s) → Bool) (first : Bool) :
    evaluate .cnf (grid k r s first).rows (Sum.elim b y)=
      evaluate .cnf (GridRows.rows k r s first) (attach b y) := by
  change evaluate .cnf (substitute rename (GridRows.rows k r s first)) (Sum.elim b y)=_
  rw [evaluate_substitute]
  congr 1
  funext v
  cases v <;> rfl

def completion {k r s : Nat} (b : Fin k → Bool) (first : Bool) :
    WitnessEquiv (Fibre (grid k r s first) b) (GridWitnesses.Completion (r:=r) (s:=s) b first) where
  encode a := ⟨attach b a.val,fun _ => rfl,(attached b a.val first).symm.trans a.property⟩
  decode a := ⟨fun i => a.val (.inr ((helperCode r s).decode i)),by
    apply (attached b (fun i => a.val (.inr ((helperCode r s).decode i))) first).trans
    have same : attach b (fun i => a.val (.inr ((helperCode r s).decode i)))=a.val := by
      funext i
      cases i with
      | inl p => exact (a.property.1 p).symm
      | inr h => simp [attach,(helperCode r s).decode_encode]
    rw [same]
    exact a.property.2⟩
  decode_encode a := by
    apply Subtype.ext
    funext i
    exact congrArg a.val ((helperCode r s).encode_decode i)
  encode_decode a := by
    apply Subtype.ext
    funext i
    cases i with
    | inl p => exact (a.property.1 p).symm
    | inr h => simp [attach,(helperCode r s).decode_encode]

theorem applicable {k r s : Nat} (first : Bool) (b : Fin k → Bool) (w : Fibre (grid k r s first) b) :
    ∃ p,b p=true := by
  have selected := ((GridWitnesses.witnessed b first).decode ((completion b first).encode w)).property.1
  obtain ⟨p,_,yes⟩ := selected
  exact ⟨p,yes⟩

def decisionWitness {k r s : Nat} (b : Fin k → Bool) (cover : k≤(r+2)*(s+2)) :
    WitnessEquiv {p : Fin k // b p=true} (Fibre (grid k r s false) b) :=
  (GridWitnesses.decision b cover).trans (completion b false).symm

def exactWitness {k r s : Nat} (b : Fin k → Bool) (cover : k≤(r+2)*(s+2)) (good : ∃ p,b p=true) :
    WitnessEquiv Unit (Fibre (grid k r s true) b) :=
  (GridWitnesses.exactWitnesses b cover good).trans (completion b true).symm

end NPFormal.GridLocal
