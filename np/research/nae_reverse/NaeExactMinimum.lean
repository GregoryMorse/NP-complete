import NPFormal.TripleCatalogues.AnchoredNAE5

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeExactMinimum
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge TripleCatalogues

/-- The two anchored worlds retain bits 0–2 and vary private bit 4. -/
def realizes (rows : Formula (Fin 5)) : Prop :=
  ∀ input : Fin 8, ([input.val, input.val + 16].filter
    (fun u => evaluate .nae rows (world 5 u))).length = if input.val = 0 then 0 else 1

private def mask (id : Nat) : Nat := if id = 61 then 0 else AnchoredNAE5Mask id
private def passes (id u : Nat) : Bool := !(mask id).testBit u
private def pool : List Nat := List.range 62
private def positive : List (Fin 8) := (List.finRange 8).filter (fun i => i.val != 0)

private def live (bits : Nat) : Bool :=
  positive.all (fun i => !(bits.testBit i.val && bits.testBit (i.val + 16)))

private def exactMask (bits : Nat) : Bool :=
  bits.testBit 0 && bits.testBit 16 &&
    positive.all (fun i => bits.testBit i.val != bits.testBit (i.val + 16))

private def rejectAt (first : Nat) : Bool :=
  let a := mask first
  if live a then pool.all (fun second =>
    let b := a ||| mask second
    if live b then pool.all (fun third => !exactMask (b ||| mask third)) else true)
  else true

/-- Check each starting slice separately to bound kernel reduction memory. -/
private def checkedSlice (start size : Nat) : Bool := (List.range' start size).all rejectAt
private theorem slice_def (start size : Nat) :
    checkedSlice start size = (List.range' start size).all rejectAt := rfl

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem rejected0 : checkedSlice 0 8 = true := by decide
private theorem rejected8 : checkedSlice 8 8 = true := by decide
private theorem rejected16 : checkedSlice 16 8 = true := by decide
private theorem rejected24 : checkedSlice 24 8 = true := by decide
private theorem rejected32 : checkedSlice 32 8 = true := by decide
private theorem rejected40 : checkedSlice 40 8 = true := by decide
private theorem rejected48 : checkedSlice 48 8 = true := by decide
private theorem rejected56 : checkedSlice 56 6 = true := by decide

private theorem all_rejected : pool.all rejectAt = true := by
  have split : pool =
      List.range' 0 8 ++ List.range' 8 8 ++ List.range' 16 8 ++ List.range' 24 8 ++
      List.range' 32 8 ++ List.range' 40 8 ++ List.range' 48 8 ++ List.range' 56 6 := by decide
  rw [split]
  simp only [List.all_append,← slice_def,rejected0,rejected8,rejected16,rejected24,
    rejected32,rejected40,rejected48,rejected56,Bool.and_self]

private theorem allowed_worlds (x : Fin 8) :
    x.val ∈ AnchoredNAE5Worlds ∧ x.val + 16 ∈ AnchoredNAE5Worlds := by
  have h := x.isLt
  simp only [AnchoredNAE5Worlds, List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem encode_row (row : List (Signed (Fin 5))) (arity : row.length = 3) :
    ∃ id ∈ pool, ∀ u ∈ AnchoredNAE5Worlds, passes id u = rowValue .nae row u := by
  obtain ⟨a,b,c,rfl⟩ := triple_of_length row arity
  have ha := List.all_eq_true.mp AnchoredNAE5Reflected a (literal_mem a)
  have hb := List.all_eq_true.mp ha b (literal_mem b)
  have hc := List.all_eq_true.mp hb c (literal_mem c)
  cases r : AnchoredNAE5Represent a b c with
  | none =>
    refine ⟨61,by decide,?_⟩
    intro u hu
    have all : ∀ u ∈ AnchoredNAE5Worlds, rowValue .nae [a,b,c] u = true := by
      simpa only [r,List.all_eq_true] using hc
    simp [passes,mask,all u hu]
  | some id =>
    have all : id < 61 ∧ ∀ u ∈ AnchoredNAE5Worlds,
        rowValue .nae [a,b,c] u = AnchoredNAE5Holds id u := by
      simpa only [r,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] using hc
    refine ⟨id,List.mem_range.mpr (by omega),?_⟩
    intro u hu
    rw [all.2 u hu]
    have off : id ≠ 61 := by omega
    simp [passes,mask,off,AnchoredNAE5Holds]

private theorem encode_rows (rows : Formula (Fin 5)) (arity : ∀ row ∈ rows, row.length = 3) :
    ∃ ids : List Nat, ids.length = rows.length ∧ (∀ id ∈ ids, id ∈ pool) ∧
      ∀ u ∈ AnchoredNAE5Worlds, accepts passes ids u = evaluate .nae rows (world 5 u) := by
  induction rows with
  | nil => exact ⟨[],rfl,by simp,fun _ _ => rfl⟩
  | cons row rest ih =>
    obtain ⟨id,member,equivalent⟩ := encode_row row (arity row (by simp))
    obtain ⟨ids,length,members,tail⟩ := ih (fun row seen => arity row (by simp [seen]))
    refine ⟨id::ids,by simp [length],?_,?_⟩
    · intro other seen
      rcases List.mem_cons.mp seen with rfl | inTail
      · exact member
      · exact members other inTail
    · intro u hu
      change (passes id u && accepts passes ids u) =
        (rowValue .nae row u && evaluate .nae rest (world 5 u))
      rw [equivalent u hu,tail u hu]

private theorem three_slots (ids : List Nat) (budget : ids.length ≤ 3) :
    ∃ a b c : Nat, ids ++ List.replicate (3 - ids.length) 61 = [a,b,c] := by
  apply triple_of_length
  simp only [List.length_append,List.length_replicate]
  omega

private theorem pad_passes (n u : Nat) : accepts passes (List.replicate n 61) u = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [accepts,List.replicate_succ,passes,mask] at ih ⊢

private theorem bit_semantics (a b c u : Nat) :
    accepts passes [a,b,c] u = !((mask a ||| mask b ||| mask c).testBit u) := by
  simp [accepts,passes,Bool.not_or,Bool.and_assoc]

private theorem mask_of_exact (rows : Formula (Fin 5)) (bits : Nat)
    (good : realizes rows) (rel : ∀ u ∈ AnchoredNAE5Worlds,
      evaluate .nae rows (world 5 u) = !(bits.testBit u)) : exactMask bits = true := by
  have fibers (i : Fin 8) := good i
  have both (i : Fin 8) :
      ([i.val, i.val + 16].filter (fun u => !(bits.testBit u))).length =
        if i.val = 0 then 0 else 1 := by
    simpa only [List.filter_cons,List.filter_nil,rel i.val (allowed_worlds i).1,
      rel (i.val + 16) (allowed_worlds i).2] using fibers i
  have zero := both 0
  change ([0,16].filter (fun u => !(bits.testBit u))).length = 0 at zero
  have z : (bits.testBit 0 && bits.testBit 16) = true := by
    cases h0 : bits.testBit 0 <;> cases h1 : bits.testBit 16 <;> simp_all
  simp only [exactMask,z,Bool.true_and,List.all_eq_true]
  intro i hi
  have ne : i.val ≠ 0 := by simpa using (List.mem_filter.mp hi).2
  have one := both i
  simp only [ne,ite_false] at one
  cases h0 : bits.testBit i.val <;> cases h1 : bits.testBit (i.val+16) <;> simp_all

private theorem live_before (a b : Nat) (good : exactMask (a ||| b) = true) : live a = true := by
  simp only [live,List.all_eq_true]
  intro i hi
  have goodRows : positive.all (fun i =>
      (a ||| b).testBit i.val != (a ||| b).testBit (i.val + 16)) = true := by
    exact (Bool.and_eq_true_iff.mp good).2
  have pos := List.all_eq_true.mp goodRows i hi
  rw [Nat.testBit_or,Nat.testBit_or] at pos
  cases h0 : a.testBit i.val <;> cases h1 : a.testBit (i.val+16) <;> simp_all

/-- Four triples are necessary even with arbitrary signs and repetitions when
    there is a fixed false reference and one private helper. -/
theorem four_triples_minimum (rows : Formula (Fin 5)) (arity : ∀ row ∈ rows, row.length = 3)
    (good : realizes rows) : 4 ≤ rows.length := by
  by_cases enough : 4 ≤ rows.length
  · exact enough
  exfalso
  obtain ⟨ids,length,members,equivalent⟩ := encode_rows rows arity
  obtain ⟨a,b,c,layout⟩ := three_slots ids (by omega)
  have all : ∀ id ∈ [a,b,c], id ∈ pool := by
    intro id seen
    rw [← layout,List.mem_append] at seen
    rcases seen with old | pad
    · exact members id old
    · have h := List.eq_of_mem_replicate pad
      rw [h]
      decide
  have relation (u : Nat) (hu : u ∈ AnchoredNAE5Worlds) :
      evaluate .nae rows (world 5 u) = !((mask a ||| mask b ||| mask c).testBit u) := by
    rw [← equivalent u hu,← bit_semantics,← layout]
    simp only [accepts,List.all_append]
    have pad := pad_passes (3 - ids.length) u
    simp only [accepts] at pad
    rw [pad,Bool.and_true]
  have goodMask := mask_of_exact rows _ good relation
  have hAB : live (mask a ||| mask b) = true := live_before _ _ goodMask
  have hA : live (mask a) = true := by
    apply live_before (mask a) (mask b ||| mask c)
    rwa [← Nat.or_assoc]
  have ha := List.all_eq_true.mp all_rejected a (all a (by simp))
  simp only [rejectAt,hA,ite_true] at ha
  have hb := List.all_eq_true.mp ha b (all b (by simp))
  simp only [hAB,ite_true] at hb
  have hc := List.all_eq_true.mp hb c (all c (by simp))
  simp [goodMask] at hc

end NPFormal.NaeExactMinimum
