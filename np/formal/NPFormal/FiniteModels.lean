import NPFormal.EncodingBounds
set_option linter.unusedSimpArgs false

namespace NPFormal.FiniteModels
open Complexity.SAT

def promote {A : Type} (predicate : A → Bool) (a : A) : Option {x // predicate x = true} :=
  if h : predicate a = true then some ⟨a,h⟩ else none

theorem promote_val {A : Type} {predicate : A → Bool} {a : A} {b : {x // predicate x = true}}
    (h : promote predicate a = some b) : b.val = a := by
  unfold promote at h
  split at h
  · cases h
    rfl
  · simp at h

def filterEnumeration {A : Type} (ea : Enumeration A) (predicate : A → Bool) :
    Enumeration {a // predicate a = true} where
  values := ea.values.filterMap (promote predicate)
  nodup := by
    apply List.pairwise_filterMap.mpr
    apply ea.nodup.imp
    intro a b hab x hx y hy he
    exact hab ((promote_val hx).symm.trans ((congrArg Subtype.val he).trans (promote_val hy)))
  complete a := List.mem_filterMap.mpr ⟨a.val,ea.complete _,by simp [promote,a.property]⟩

theorem filterEnumeration_length {A : Type} (ea : Enumeration A) (predicate : A → Bool) :
    (filterEnumeration ea predicate).values.length = (ea.values.filter predicate).length := by
  change (ea.values.filterMap (promote predicate)).length = _
  induction ea.values with
  | nil => rfl
  | cons a xs ih =>
    cases hp : predicate a <;> simp [promote,hp,ih]

def Model (n : Nat) (cs : Complexity.SAT.CNF) :=
  {a : Fin n → Bool // evalCNF (PalomarBridge.extend a) cs = true}

def enumeration (n : Nat) (cs : Complexity.SAT.CNF) : Enumeration (Model n cs) :=
  filterEnumeration (CanonicalColumns.columns n) (fun a => evalCNF (PalomarBridge.extend a) cs)

theorem enumeration_length (n : Nat) (cs : Complexity.SAT.CNF) :
    (enumeration n cs).values.length = EncodingBounds.modelCount n cs :=
  filterEnumeration_length _ _

def compilerEquiv (f : NPFormal.CNF) :
    WitnessEquiv (Model f.n (PalomarBridge.formula f))
      (Model (FlatCompiler.output f).1 (FlatCompiler.output f).2) where
  encode a := ⟨FlatCompiler.encoding f a.val,FlatCompiler.encoding_valid f a.val (by
    have h := (PalomarBridge.eval_iff f (PalomarBridge.extend a.val)).mp a.property
    simpa only [PalomarBridge.restrict_extend] using h)⟩
  decode w := ⟨PalomarBridge.restrict f.n (PalomarBridge.extend w.val),by
    apply (PalomarBridge.eval_iff f _).mpr
    rw [PalomarBridge.restrict_extend]
    exact FlatCompiler.decoding_valid f w.val w.property⟩
  decode_encode a := Subtype.ext (FlatCompiler.decode_encode f a.val)
  encode_decode w := Subtype.ext (FlatCompiler.encode_decode f w.val w.property)

/-- An arbitrary-size finite count theorem for the concrete flattened compiler,
including declared free variables. No enumeration-size experiment is assumed. -/
theorem compiled_count (f : NPFormal.CNF) :
    EncodingBounds.modelCount (FlatCompiler.output f).1 (FlatCompiler.output f).2 =
      EncodingBounds.modelCount f.n (PalomarBridge.formula f) := by
  classical
  letI : BEq (Model (FlatCompiler.output f).1 (FlatCompiler.output f).2) :=
    ⟨fun a b => decide (a = b)⟩
  letI : LawfulBEq (Model (FlatCompiler.output f).1 (FlatCompiler.output f).2) := {
    eq_of_beq := of_decide_eq_true
    rfl := of_decide_eq_self_eq_true _
  }
  have h := witness_count_eq (compilerEquiv f) (enumeration _ _) (enumeration _ _)
  simpa only [enumeration_length] using h.symm

end NPFormal.FiniteModels
