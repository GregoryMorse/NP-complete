import NPFormal.BitCodes
import NPFormal.Composition
set_option Elab.async false
namespace NPFormal.IsolatedOR4

def forward (u : Fin 16) : Nat := match u.val with
  | 1 => 10 | 2 => 11 | 3 => 13 | 4 => 14 | 5 => 15
  | 6 => 18 | 7 => 19 | 8 => 21 | 9 => 22 | 10 => 23
  | 11 => 26 | 12 => 27 | 13 => 29 | 14 => 30 | 15 => 31
  | _ => 0

def backward (v : Fin 32) : Nat := match v.val with
  | 10 => 1 | 11 => 2 | 13 => 3 | 14 => 4 | 15 => 5
  | 18 => 6 | 19 => 7 | 21 => 8 | 22 => 9 | 23 => 10
  | 26 => 11 | 27 => 12 | 29 => 13 | 30 => 14 | 31 => 15
  | _ => 0

theorem forward_bound : ∀ u, forward u < 32 := by decide +kernel
theorem backward_bound : ∀ v, backward v < 16 := by decide +kernel

def encodeCode (u : Fin 16) : Fin 32 := ⟨forward u, forward_bound u⟩
def decodeCode (v : Fin 32) : Fin 16 := ⟨backward v, backward_bound v⟩

def source (u : Fin 16) : Bool := u.val != 0
def target (v : Fin 32) : Bool :=
  ((v.val.testBit 0) || (v.val.testBit 1)) &&
  ((v.val.testBit 1) || (v.val.testBit 2)) &&
  ((v.val.testBit 3) || (v.val.testBit 4))

theorem encode_valid : ∀ u, source u = true → target (encodeCode u) = true := by decide +kernel
theorem decode_valid : ∀ v, target v = true → source (decodeCode v) = true := by decide +kernel
theorem left_inverse : ∀ u, source u = true → decodeCode (encodeCode u) = u := by decide +kernel
theorem right_inverse : ∀ v, target v = true → encodeCode (decodeCode v) = v := by decide +kernel

def codeEquivalence : WitnessEquiv {u // source u = true} {v // target v = true} where
  encode u := ⟨encodeCode u.val, encode_valid u.val u.property⟩
  decode v := ⟨decodeCode v.val, decode_valid v.val v.property⟩
  decode_encode u := Subtype.ext (left_inverse u.val u.property)
  encode_decode v := Subtype.ext (right_inverse v.val v.property)

def sourceVector (a : Fin 4 → Bool) : Bool := source ((BitCodes.equivalence 4).encode a)
def targetVector (a : Fin 5 → Bool) : Bool := target ((BitCodes.equivalence 5).encode a)

def vectorEquivalence : WitnessEquiv {a // sourceVector a = true} {b // targetVector b = true} :=
  (WitnessEquiv.restrict (BitCodes.equivalence 4) (fun a => sourceVector a = true) (fun u => source u = true) (fun _ => Iff.rfl)).trans
    (codeEquivalence.trans (WitnessEquiv.restrict (BitCodes.equivalence 5) (fun a => targetVector a = true)
      (fun v => target v = true) (fun _ => Iff.rfl)).symm)

theorem source_count : ((List.finRange 16).filter source).length = 15 := by decide
theorem target_count : ((List.finRange 32).filter target).length = 15 := by decide

/-- Two normalized clauses have this many models on their union of variables.
The semantic normalization/support bridge is a separate written obligation. -/
def pairCount (a b r : Nat) (compatible : Bool) : Nat :=
  2^(a+b-r) - (2^(a+b-r-a) + 2^(a+b-r-b) - if compatible then 1 else 0)

theorem pair_no_multiple_fifteen : ∀ (a b r : Fin 4) (compatible : Bool),
    r.val ≤ a.val → r.val ≤ b.val →
    (r.val = 0 → compatible = true) →
    pairCount a.val b.val r.val compatible = 0 ∨
      pairCount a.val b.val r.val compatible % 15 ≠ 0 := by decide +kernel

theorem read_once_width_three : ∀ (a b c : Fin 4),
    (2^a.val-1)*(2^b.val-1)*(2^c.val-1) % 5 ≠ 0 ∨
      (2^a.val-1)*(2^b.val-1)*(2^c.val-1) = 0 := by decide +kernel


def targetTruth (a : Fin 5 → Bool) : Bool :=
  ((a 0) || (a 1)) && ((a 1) || (a 2)) && ((a 3) || (a 4))

theorem source_truth_codes : ∀ u : Fin 16,
    source u = (List.finRange 4).any (TemplateBridge.world 4 u.val) := by decide +kernel

theorem target_truth_codes : ∀ v : Fin 32,
    target v = targetTruth (TemplateBridge.world 5 v.val) := by decide +kernel

theorem source_vector_semantics (a : Fin 4 → Bool) :
    sourceVector a = (List.finRange 4).any a := by
  have h := source_truth_codes ((BitCodes.equivalence 4).encode a)
  change sourceVector a = (List.finRange 4).any (TemplateBridge.world 4 (BitCodes.encode 4 a)) at h
  rw [BitCodes.decode_encode] at h
  exact h

theorem target_vector_semantics (a : Fin 5 → Bool) :
    targetVector a = targetTruth a := by
  have h := target_truth_codes ((BitCodes.equivalence 5).encode a)
  change targetVector a = targetTruth (TemplateBridge.world 5 (BitCodes.encode 5 a)) at h
  rw [BitCodes.decode_encode] at h
  exact h

/-- One unused target bit gives exactly two witnesses per decoded source. -/
def strictCodeEquivalence : WitnessEquiv ({v // target v = true} × Bool)
    ({u // source u = true} × Fin 2) := codeEquivalence.symm.product WitnessEquiv.boolFin

end NPFormal.IsolatedOR4
