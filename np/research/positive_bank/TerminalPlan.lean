import TerminalBlocks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace PositiveBank.Orientation
open NPFormal NPFormal.TripleBridge
variable {n : Nat}

def literalValues (t : Triple n) (x : Fin n → Bool) : Mask :=
  (t.first.eval x,t.second.eval x,t.third.eval x)

def emitted (m : Mask) (t : Triple n) (x : Fin n → Bool) (a : Aux) :=
  block (high m) (rotate m (literalValues (turn m t) x)) a

def privateWord (m : Mask) (t : Triple n) (x : Fin n → Bool) :=
  let u := rotate m (literalValues t x)
  fill (high m) u.1 u.2.1 u.2.2

theorem swap (b : Bool) (l : Literal n) (x : Fin n → Bool) :
    (twist b l).eval x = changeBit b (l.eval x) := by
  cases b <;> cases pos : l.positive <;> simp [twist,changeBit,Literal.eval,pos]

theorem clause (one : Bool) (m : Mask) (ok : allowed one m = true)
    (t : Triple n) (x : Fin n → Bool) (a : Aux) :
    emitted m t x a = true ↔ sat (literalValues t x) = true ∧ a = privateWord m t x := by
  have inv : literalValues (turn m t) x = invert m (literalValues t x) := by
    simp [literalValues,turn,invert,swap]
  unfold emitted
  rw [inv]
  exact local_exact one m (literalValues t x) ok a

/-- A plan stores its three source literals and its mask per block.
The five helpers are private to the block with that index. -/
abbrev Plan (n k : Nat) := Fin k → Triple n × Mask
variable {k : Nat}
def original (p : Plan n k) (x : Fin n → Bool) :=
  ∀ i, sat (literalValues (p i).1 x) = true

def compiled (p : Plan n k) (w : (Fin n → Bool) × (Fin k → Aux)) :=
  ∀ i, emitted (p i).2 (p i).1 w.1 (w.2 i) = true

def witnesses (one : Bool) (p : Plan n k) (ok : ∀ i, allowed one (p i).2 = true) :
    WitnessEquiv {x // original p x} {w // compiled p w} where
  encode x := ⟨(x.val,fun i => privateWord (p i).2 (p i).1 x.val),
    fun i => (clause one _ (ok i) _ _ _).mpr ⟨x.property i,rfl⟩⟩
  decode w := ⟨w.val.1,fun i => ((clause one _ (ok i) _ _ _).mp (w.property i)).1⟩
  decode_encode _ := rfl
  encode_decode w := Subtype.ext (Prod.ext rfl (funext fun i =>
    ((clause one _ (ok i) _ _ _).mp (w.property i)).2.symm))

/-- Minimum split cost at a given budget, with free labels counted once.
The right hand side is a partial assignment with a local completion for
each clause. Split positions are allowed to disagree across occurrences. -/
theorem budget (p : Input) (one : Bool) (b : Nat) :
    (∃ us, Layout one p.tape us ∧ (mixed ⟨p.n,us⟩).length ≤ b) ↔
    ∃ D : List (Fin p.n), D.length ≤ b ∧ ∃ x, ∀ t ∈ p.tape, possible one D x t := by
  constructor
  · rintro ⟨us,h,len⟩
    exact ⟨_,len,(split_iff p one _).mp ⟨us,h,fun _ e => e⟩⟩
  · rintro ⟨D,len,ok⟩
    obtain ⟨us,h,sub⟩ := (split_iff p one D).mpr ok
    have nd : (mixed ⟨p.n,us⟩).Nodup := (List.nodup_finRange _).filter _
    exact ⟨us,h,Nat.le_trans (nd.length_le_of_subset sub) len⟩

end PositiveBank.Orientation
