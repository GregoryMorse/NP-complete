import CliquePartitionWords
import NPFormal.BitCodes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PartitionDomains
open CliquePartitionWords

def labels {n : Nat} (k : Nat) (i : Fin n) : Nat := min (i.val+1) k

/-- Every vertex's triangular domain follows from canonical label growth. -/
theorem in_domain {n : Nat} {w : Word n} (growth : Growth w) {k : Nat} (bound : Bounded w k)
    (i : Fin n) : w i<labels k i :=
  Nat.lt_min.mpr ⟨Nat.lt_succ_of_le (growth_label w growth i),bound i⟩

def bits (d : Nat) : Nat := if d≤1 then 0 else (d-1).log2+1

theorem fits (d : Nat) : d≤2^bits d := by
  by_cases trivial : d≤1
  · simpa only [bits,ite_eq_left trivial,Nat.pow_zero] using trivial
  · have fit := Nat.lt_log2_self (n:=d-1)
    rw [bits,ite_eq_right trivial]
    omega

theorem bits_minimal (d b : Nat) (fit : d≤2^b) : bits d≤b := by
  by_cases trivial : d≤1
  · simp [bits,trivial]
  · have positive : d-1≠0 := by omega
    rw [bits,ite_eq_right trivial]
    apply Nat.succ_le_of_lt
    exact (Nat.log2_lt positive).mpr (by omega)

def BitDomain (d : Nat) := {w : Fin (bits d) → Bool // BitCodes.encode (bits d) w < d}

/-- Python's test-bit encoder and little-endian decoder on one triangular row. -/
def bitCodec (d : Nat) : WitnessEquiv (Fin d) (BitDomain d) where
  encode i := ⟨TemplateBridge.world (bits d) i.val,by
    rw [BitCodes.encode_world _ _ (Nat.lt_of_lt_of_le i.isLt (fits d))]
    exact i.isLt⟩
  decode w := ⟨BitCodes.encode (bits d) w.val,w.property⟩
  decode_encode i := Fin.ext (BitCodes.encode_world _ _ (Nat.lt_of_lt_of_le i.isLt (fits d)))
  encode_decode w := Subtype.ext (BitCodes.decode_encode _ w.val)

def complete (n : Nat) : SymmetricGraphs.Instance :=
  GraphComplements.complement (emptyGraph n)

/-- On a complete graph every value in the triangular domain really occurs. -/
def realize (n k : Nat) (i : Fin n) (a : Fin (labels k i)) :
    Solutions problem ⟨complete n,(k : Int)⟩ := by
  have size := Nat.lt_min.mp a.isLt
  refine ⟨fun j => min j.val a.val,Int.natCast_nonneg _,?_,?_,?_⟩
  · intro j
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) size.2
  · intro j c low
    obtain ⟨before,small⟩ := Nat.lt_min.mp low
    exact ⟨⟨c,Nat.lt_trans before j.isLt⟩,before,Nat.min_eq_left (Nat.le_of_lt small)⟩
  · intro u v order _
    change Fin n at u v
    exact (GraphComplements.offdiagonal (emptyGraph n) u v (Fin.ne_of_lt order)).trans rfl

theorem realize_label (n k : Nat) (i : Fin n) (a : Fin (labels k i)) :
    (realize n k i a).val i=a.val := by
  change min i.val a.val=a.val
  exact Nat.min_eq_right (Nat.le_of_lt_succ (Nat.lt_min.mp a.isLt).1)

/-- A standalone row decoder must distinguish all these values on the same input graph. -/
theorem complete_row_minimum (n k : Nat) (i : Fin n) (b : Nat)
    (write : Solutions problem ⟨complete n,(k : Int)⟩ → (Fin b → Bool))
    (read : (Fin b → Bool) → Nat) (retained : ∀ w,read (write w)=w.val i) :
    bits (labels k i)≤b := by
  apply bits_minimal
  apply FiniteGraphCounts.retained_vertices (fun a =>
    (BitCodes.equivalence b).encode (write (realize n k i a)))
  intro a c equal
  have stored := (BitCodes.equivalence b).encode_injective equal
  apply Fin.ext
  simpa only [retained,realize_label] using congrArg read stored

end NPFormal.PartitionDomains
