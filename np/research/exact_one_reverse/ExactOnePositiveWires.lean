import NPFormal.GadgetSubstitution
import ExactOneTerminals

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactOnePositiveWires
open GadgetSubstitution

inductive Wire (n r : Nat) where
  | input (i : Fin n)
  | complement (j : Fin r)
  | off
  | on

structure Slots (n r : Nat) where
  find : Fin n → Option (Fin r)
  owner : Fin r → Fin n
  agreement : ∀ i j, find i = some j → owner j = i

def Covered {n r : Nat} (slots : Slots n r) (rows : Formula (Fin n)) : Prop :=
  ∀ row ∈ rows, ∀ l ∈ row, l.positive = false → ∃ j, slots.find l.var = some j

def positive {n r : Nat} (wire : Wire n r) : Signed (Wire n r) := ⟨wire,true⟩

def translated {n r : Nat} (slots : Slots n r) (literal : Signed (Fin n)) : Signed (Wire n r) :=
  if literal.positive then positive (.input literal.var)
  else positive ((slots.find literal.var).elim (.input literal.var) Wire.complement)

def header (n r : Nat) : List (Signed (Wire n r)) :=
  [positive .off,positive .off,positive .on]

def binding {n r : Nat} (slots : Slots n r) (j : Fin r) : List (Signed (Wire n r)) :=
  [positive (.input (slots.owner j)),positive (.complement j),positive .off]

def tape {n r : Nat} (slots : Slots n r) (rows : Formula (Fin n)) : Formula (Wire n r) :=
  header n r :: (List.finRange r).map (binding slots) ++ rows.map (List.map (translated slots))

def encode {n r : Nat} (slots : Slots n r) (source : Fin n → Bool) : Wire n r → Bool
  | .input i => source i
  | .complement j => !(source (slots.owner j))
  | .off => false
  | .on => true

def decode {n r : Nat} (target : Wire n r → Bool) : Fin n → Bool := fun i => target (.input i)

def coerces {n r : Nat} (slots : Slots n r) (w : Wire n r → Bool) : Prop :=
  w .off = false ∧ w .on = true ∧ ∀ j, w (.complement j) = !(w (.input (slots.owner j)))

private theorem header_semantics {n r : Nat} (w : Wire n r → Bool) :
    rowTruth .exactOne ((header n r).map (fun l => l.eval w)) = true ↔ w .off = false ∧ w .on = true := by
  change ExactOneTerminals.triple (w .off) (w .off) (w .on) = true ↔ _
  cases w .off <;> cases w .on <;> decide

private theorem binding_semantics {n r : Nat} (slots : Slots n r) (w : Wire n r → Bool)
    (anchor : w .off = false) (j : Fin r) :
    rowTruth .exactOne ((binding slots j).map (fun l => l.eval w)) = true ↔
      w (.complement j) = !(w (.input (slots.owner j))) := by
  change ExactOneTerminals.triple (w (.input (slots.owner j))) (w (.complement j)) (w .off) = true ↔ _
  rw [anchor]
  cases w (.input (slots.owner j)) <;> cases w (.complement j) <;> decide

theorem literal_values {n r : Nat} (slots : Slots n r) (rows : Formula (Fin n)) (covered : Covered slots rows)
    (w : Wire n r → Bool) (bound : coerces slots w)
    (row : List (Signed (Fin n))) (present : row ∈ rows) (l : Signed (Fin n)) (member : l ∈ row) :
    (translated slots l).eval w = l.eval (decode w) := by
  cases sign : l.positive
  · obtain ⟨j,h⟩ := covered row present l member sign
    simp [translated,positive,Signed.eval,decode,sign,h,bound.2.2,slots.agreement _ _ h]
  · simp [translated,positive,Signed.eval,decode,sign]

theorem tape_semantics {n r : Nat} (slots : Slots n r) (rows : Formula (Fin n))
    (cover : Covered slots rows) (w : Wire n r → Bool) :
    evaluate .exactOne (tape slots rows) w = true ↔
      coerces slots w ∧ evaluate .exactOne rows (decode w) = true := by
  let translatedRows := rows.map (List.map (translated slots))
  have suffix (h : coerces slots w) :
      evaluate .exactOne translatedRows w = evaluate .exactOne rows (decode w) := by
    unfold translatedRows evaluate
    rw [List.all_map]
    have same (row : List (Signed (Fin n))) (mem : row ∈ rows) :
        rowTruth .exactOne ((row.map (translated slots)).map (fun l => l.eval w)) =
          rowTruth .exactOne (row.map (fun l => l.eval (decode w))) := by
      rw [List.map_map]
      apply congrArg (rowTruth .exactOne)
      exact List.map_congr_left (fun l hl => literal_values slots rows cover w h row mem l hl)
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,Function.comp_def]
    exact ⟨fun sat row mem => (same row mem).symm.trans (sat row mem),
      fun sat row mem => (same row mem).trans (sat row mem)⟩
  have before : evaluate .exactOne (tape slots rows) w = true ↔
      rowTruth .exactOne ((header n r).map (fun l => l.eval w)) = true ∧
      (∀ j, rowTruth .exactOne ((binding slots j).map (fun l => l.eval w)) = true) ∧
      evaluate .exactOne translatedRows w = true := by
    simp [tape,evaluate,List.all_append,List.all_map,List.all_eq_true,Function.comp_def,translatedRows]
  rw [before,header_semantics]
  constructor
  · rintro ⟨⟨hf,ht⟩,bindings,sat⟩
    have bound : coerces slots w := ⟨hf,ht,fun j => (binding_semantics slots w hf j).mp (bindings j)⟩
    exact ⟨bound,(suffix bound).symm.trans sat⟩
  · rintro ⟨bound,sat⟩
    exact ⟨⟨bound.1,bound.2.1⟩,fun j => (binding_semantics slots w bound.1 j).mpr (bound.2.2 j),
      (suffix bound).trans sat⟩

theorem encode_forces {n r : Nat} (slots : Slots n r) (w : Fin n → Bool) :
    coerces slots (encode slots w) := ⟨rfl,rfl,fun _ => rfl⟩

theorem recover_word {n r : Nat} (slots : Slots n r) (w : Wire n r → Bool)
    (bound : coerces slots w) : encode slots (decode w) = w := by
  funext wire
  cases wire with
  | input i => rfl
  | complement j => exact (bound.2.2 j).symm
  | off => exact bound.1.symm
  | on => exact bound.2.1.symm

def witnessed {n r : Nat} (slots : Slots n r) (rows : Formula (Fin n)) (cover : Covered slots rows) :
    WitnessEquiv {w : Fin n → Bool // evaluate .exactOne rows w = true}
      {w : Wire n r → Bool // evaluate .exactOne (tape slots rows) w = true} where
  encode w := ⟨encode slots w.val,(tape_semantics slots rows cover _).mpr ⟨encode_forces slots _,w.property⟩⟩
  decode w := ⟨decode w.val,((tape_semantics slots rows cover _).mp w.property).2⟩
  decode_encode _ := rfl
  encode_decode w := Subtype.ext (recover_word slots _ ((tape_semantics slots rows cover _).mp w.property).1)

theorem emitted_size {n r : Nat} (slots : Slots n r) (rows : Formula (Fin n)) :
    (tape slots rows).length = rows.length + r + 1 := by
  simp [tape,Nat.add_assoc,Nat.add_comm]

theorem tape_positive {n r : Nat} (slots : Slots n r) (rows : Formula (Fin n)) :
    ∀ row ∈ tape slots rows, ∀ l ∈ row, l.positive = true := by
  intro row mem l seen
  simp only [tape,List.mem_cons,List.mem_append] at mem
  rcases mem with (rfl | bindings) | translatedRows
  · simp [header] at seen
    rcases seen with rfl | rfl <;> rfl
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp bindings
    simp [binding] at seen
    rcases seen with rfl | rfl | rfl <;> rfl
  · obtain ⟨row,_,rfl⟩ := List.mem_map.mp translatedRows
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp seen
    cases h : p.positive <;> simp [translated,h,positive]

theorem no_wires_is_positive {n : Nat} (slots : Slots n 0) (rows : Formula (Fin n))
    (cover : Covered slots rows) : ∀ row ∈ rows, ∀ l ∈ row, l.positive = true := by
  intro row present l found
  cases h : l.positive
  · obtain ⟨j,_⟩ := cover row present l found h
    exact Fin.elim0 j
  · rfl

theorem tape_width {n r : Nat} (slots : Slots n r) (rows : Formula (Fin n))
    (three : ∀ row ∈ rows, row.length = 3) : ∀ row ∈ tape slots rows, row.length = 3 := by
  intro row mem
  simp only [tape,List.mem_cons,List.mem_append] at mem
  rcases mem with (rfl | bindings) | translatedRows
  · rfl
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp bindings
    rfl
  · obtain ⟨row,original,rfl⟩ := List.mem_map.mp translatedRows
    simpa using three row original

end NPFormal.ExactOnePositiveWires
