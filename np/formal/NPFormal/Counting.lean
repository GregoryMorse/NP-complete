import NPFormal.Witness

namespace NPFormal

/-- A finite enumeration must be duplicate-free and complete. -/
structure Enumeration (A : Type) where
  values : List A
  nodup : values.Nodup
  complete : ∀ a, a ∈ values

theorem map_nodup {A B : Type} (e : WitnessEquiv A B) (xs : List A) (h : xs.Nodup) :
    (xs.map e.encode).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro ha
    obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
    have : b = a := e.encode_injective he
    exact h.1 (this ▸ hb)

/-- Transport an executable complete enumeration through a witness equivalence. -/
def Enumeration.map {A B : Type} (ea : Enumeration A) (e : WitnessEquiv A B) : Enumeration B where
  values := ea.values.map e.encode
  nodup := map_nodup e ea.values ea.nodup
  complete b := List.mem_map.mpr ⟨e.decode b,ea.complete _,e.encode_decode b⟩

/-- A witness bijection preserves the length of any two complete finite
enumerations. This is a count theorem, not a finite test. -/
theorem witness_count_eq {A B : Type} [BEq B] [LawfulBEq B]
    (e : WitnessEquiv A B) (ea : Enumeration A) (eb : Enumeration B) :
    ea.values.length = eb.values.length := by
  have hm := map_nodup e ea.values ea.nodup
  have hp : (ea.values.map e.encode).Perm eb.values := by
    apply List.perm_iff_count.mpr
    intro b
    have hb : b ∈ ea.values.map e.encode :=
      List.mem_map.mpr ⟨e.decode b, ea.complete _, e.encode_decode b⟩
    rw [hm.count_of_mem hb, eb.nodup.count_of_mem (eb.complete b)]
  simpa only [List.length_map] using hp.length_eq

/-- A positive instance prevents relabelling a bijection as strict division. -/
theorem witness_factor_one {A B : Type} [BEq B] [LawfulBEq B]
    (e : WitnessEquiv A B) (ea : Enumeration A) (eb : Enumeration B)
    (positive : 0<ea.values.length) (q : Nat)
    (factor : eb.values.length=ea.values.length*q) : q=1 := by
  have same := witness_count_eq e ea eb
  apply Nat.eq_of_mul_eq_mul_left positive
  simpa only [Nat.mul_one] using factor.symm.trans same.symm

end NPFormal
