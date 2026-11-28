import NPFormal.Composition
set_option linter.unusedSimpArgs false
namespace NPFormal.PrivateBlocks

/-- Product and sum over retained block indices; the empty product is one. -/
def product : (n : Nat) → (Fin n → Nat) → Nat
  | 0,_ => 1
  | n+1,q => q (Fin.last n) * product n (fun i => q i.castSucc)

def sum : (n : Nat) → (Fin n → Nat) → Nat
  | 0,_ => 0
  | n+1,q => q (Fin.last n) + sum n (fun i => q i.castSucc)

theorem product_positive (n : Nat) (q : Fin n → Nat) (h : ∀ i, 0 < q i) : 0 < product n q := by
  induction n with
  | zero => change 0 < 1; decide
  | succ n ih => exact Nat.mul_pos (h _) (ih _ (fun i => h i.castSucc))

theorem product_constant (n q : Nat) : product n (fun _ => q) = q^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [product,ih,Nat.pow_succ]; exact Nat.mul_comm _ _

theorem sum_mono (n : Nat) (a b : Fin n → Nat) (h : ∀ i, a i ≤ b i) : sum n a ≤ sum n b := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (h _) (ih _ _ (fun i => h i.castSucc))

def append (n : Nat) (Y : Fin (n+1) → Type) :
    WitnessEquiv (Y (Fin.last n) × (∀ i : Fin n, Y i.castSucc)) (∀ i, Y i) where
  encode w := Fin.lastCases w.1 w.2
  decode w := (w (Fin.last n),fun i => w i.castSucc)
  decode_encode w := by apply Prod.ext <;> simp
  encode_decode w := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def enumeration : (n : Nat) → (Y : Fin n → Type) → (∀ i, Enumeration (Y i)) → Enumeration (∀ i, Y i)
  | 0,_,_ => ⟨[fun i => Fin.elim0 i],by simp,fun a => by simp; funext i; exact Fin.elim0 i⟩
  | n+1,Y,e => ((e (Fin.last n)).product
      (enumeration n (fun i => Y i.castSucc) (fun i => e i.castSucc))).map (append n Y)

theorem enumeration_length (n : Nat) (Y : Fin n → Type) (e : ∀ i, Enumeration (Y i)) :
    (enumeration n Y e).values.length = product n (fun i => (e i).values.length) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [enumeration,Enumeration.map,List.length_map,Enumeration.product_length,ih,product]

/-- Mixed-radix coding is structural: no exponential enumeration is needed
for the witness maps, even though complete enumeration exists for tests. -/
def code : (n : Nat) → (q : Fin n → Nat) → (∀ i, 0 < q i) →
    WitnessEquiv (∀ i, Fin (q i)) (Fin (product n q))
  | 0,_,_ => {
      encode _ := ⟨0,by change 0 < 1; decide⟩
      decode _ := fun i => Fin.elim0 i
      decode_encode a := by funext i; exact Fin.elim0 i
      encode_decode a := by apply Fin.ext; have h := a.isLt; change a.val < 1 at h; change 0 = a.val; omega }
  | n+1,q,positive => (append n (fun i => Fin (q i))).symm.trans
      (((WitnessEquiv.refl _).product (code n (fun i => q i.castSucc) (fun i => positive i.castSucc))).trans
        (WitnessEquiv.finProduct (q (Fin.last n)) (product n (fun i => q i.castSucc))
          (product_positive n _ (fun i => positive i.castSucc))))

variable {n : Nat} {X : Type} {Y : Fin n → Type}

def Target (retained : X → Prop) (block : X → (i : Fin n) → Y i → Prop) :=
  {w : X × (∀ i, Y i) // retained w.1 ∧ ∀ i, block w.1 i (w.2 i)}

/-- Disjoint private blocks share only the retained boundary x. Soundness of
projection is a hypothesis; it is not smuggled into the target relation. -/
def glue (source retained : X → Prop) (block : X → (i : Fin n) → Y i → Prop)
    (q : Fin n → Nat)
    (sound : ∀ x (ys : ∀ i, Y i), retained x → (∀ i, block x i (ys i)) → source x)
    (keep : ∀ a : {x // source x}, retained a.val)
    (localEquiv : ∀ a : {x // source x}, ∀ i, WitnessEquiv {y // block a.val i y} (Fin (q i))) :
    WitnessEquiv (Target retained block) ({x // source x} × (∀ i, Fin (q i))) where
  encode w :=
    let a : {x // source x} := ⟨w.val.1,sound w.val.1 w.val.2 w.property.1 w.property.2⟩
    (a,fun i => (localEquiv a i).encode ⟨w.val.2 i,w.property.2 i⟩)
  decode w := ⟨(w.1.val,fun i => ((localEquiv w.1 i).decode (w.2 i)).val),
    keep w.1,fun i => ((localEquiv w.1 i).decode (w.2 i)).property⟩
  decode_encode w := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact congrArg Subtype.val ((localEquiv ⟨w.val.1,sound w.val.1 w.val.2 w.property.1 w.property.2⟩ i).decode_encode
        ⟨w.val.2 i,w.property.2 i⟩)
  encode_decode w := by
    apply Prod.ext
    · apply Subtype.ext; rfl
    · funext i; exact (localEquiv w.1 i).encode_decode (w.2 i)

def glueUniform (source retained : X → Prop) (block : X → (i : Fin n) → Y i → Prop)
    (q : Fin n → Nat) (positive : ∀ i, 0 < q i)
    (sound : ∀ x (ys : ∀ i, Y i), retained x → (∀ i, block x i (ys i)) → source x)
    (keep : ∀ a : {x // source x}, retained a.val)
    (localEquiv : ∀ a : {x // source x}, ∀ i, WitnessEquiv {y // block a.val i y} (Fin (q i))) :
    WitnessEquiv (Target retained block) ({x // source x} × Fin (product n q)) :=
  (glue source retained block q sound keep localEquiv).trans ((WitnessEquiv.refl _).product (code n q positive))

theorem count_uniform (source retained : X → Prop) (block : X → (i : Fin n) → Y i → Prop)
    (q : Fin n → Nat) (positive : ∀ i, 0 < q i)
    (sound : ∀ x (ys : ∀ i, Y i), retained x → (∀ i, block x i (ys i)) → source x)
    (keep : ∀ a : {x // source x}, retained a.val)
    (localEquiv : ∀ a : {x // source x}, ∀ i, WitnessEquiv {y // block a.val i y} (Fin (q i)))
    [BEq {x // source x}] [LawfulBEq {x // source x}]
    (es : Enumeration {x // source x}) (et : Enumeration (Target retained block)) :
    et.values.length = es.values.length * product n q :=
  uniform_count_eq (glueUniform source retained block q positive sound keep localEquiv) es et


/-- Decision gluing requires existence, without claiming uniform fibers. -/
theorem decision (source retained : X → Prop) (block : X → (i : Fin n) → Y i → Prop)
    (sound : ∀ x (ys : ∀ i, Y i), retained x → (∀ i, block x i (ys i)) → source x)
    (keep : ∀ a : {x // source x}, retained a.val)
    (existsLocal : ∀ a : {x // source x}, ∀ i, Nonempty {y // block a.val i y}) :
    Nonempty (Target retained block) ↔ Nonempty {x // source x} := by
  classical
  constructor
  · rintro ⟨w⟩
    exact ⟨⟨w.val.1,sound w.val.1 w.val.2 w.property.1 w.property.2⟩⟩
  · rintro ⟨a⟩
    let ys i := Classical.choice (existsLocal a i)
    exact ⟨⟨(a.val,fun i => (ys i).val),keep a,fun i => (ys i).property⟩⟩

def glueExact (source retained : X → Prop) (block : X → (i : Fin n) → Y i → Prop)
    (sound : ∀ x (ys : ∀ i, Y i), retained x → (∀ i, block x i (ys i)) → source x)
    (keep : ∀ a : {x // source x}, retained a.val)
    (localEquiv : ∀ a : {x // source x}, ∀ i, WitnessEquiv {y // block a.val i y} (Fin 1)) :
    WitnessEquiv (Target retained block) {x // source x} :=
  ((glueUniform source retained block (fun _ => 1) (fun _ => by decide) sound keep localEquiv).trans
    ((WitnessEquiv.refl _).product (WitnessEquiv.finCast (by rw [product_constant,Nat.one_pow])))).trans
      (unitProduct _)

/-- Add one explicitly present global reference after all private blocks.
Its factor is two once, independent of the number of blocks. -/
def sharedPhase {A B R : Type} {q : Nat} (blocks : WitnessEquiv B (A × Fin q))
    (phase : WitnessEquiv R (B × Bool)) : WitnessEquiv R (A × Fin (q*2)) :=
  WitnessEquiv.uniformTrans (by decide) blocks
    (phase.trans ((WitnessEquiv.refl _).product WitnessEquiv.boolFin))

theorem shared_phase_count {A B R : Type} {q : Nat}
    (blocks : WitnessEquiv B (A × Fin q)) (phase : WitnessEquiv R (B × Bool))
    [BEq A] [LawfulBEq A] (ea : Enumeration A) (er : Enumeration R) :
    er.values.length = ea.values.length * (q*2) :=
  uniform_count_eq (sharedPhase blocks phase) ea er

theorem recover_count (sourceCount targetCount n : Nat) (q : Fin n → Nat)
    (positive : ∀ i, 0 < q i) (law : targetCount = sourceCount*product n q) :
    targetCount / product n q = sourceCount := by
  rw [law]
  exact Nat.mul_div_cancel _ (product_positive n q positive)

theorem sum_constant (n q : Nat) : sum n (fun _ => q) = n*q := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum,ih,Nat.succ_mul]; exact Nat.add_comm _ _

end NPFormal.PrivateBlocks
