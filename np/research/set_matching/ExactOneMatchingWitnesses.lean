import ExactOneMatchingIncidence
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactOneMatching
open MatchingPorts (Axis)
open MatchingOccurrenceCycle (next previous next_previous previous_next extract Closed)
open PermutationMatrix (ExactlyOne)

def pair (a b : Bool) : Fin 2 → Bool := fun i => if i.val = 0 then a else b

theorem pair_exact (a b : Bool) : ExactlyOne (pair a b) ↔ a = !b := by
  rw [← IndexedExactCover.exact_column]
  have h : List.finRange 2 = [0,1] := by decide
  rw [h]
  cases a <;> cases b <;> decide

theorem triple_exact (b : Fin 3 → Bool) :
    ExactlyOne b ↔ TripleBridge.truth true (b 0) (b 1) (b 2) = true := by
  rw [← IndexedExactCover.exact_column]
  have h : List.finRange 3 = [0,1,2] := by decide
  rw [h]
  cases e₀ : b 0 <;> cases e₁ : b 1 <;> cases e₂ : b 2 <;>
    simp [e₀,e₁,e₂,TripleBridge.truth,FiniteRegions.indicator]

def Satisfies (p : Input) (w : Fin p.n → Bool) : Prop :=
  ∀ c, ExactlyOne (fun j => (literal p (occurrence c j)).eval w)

theorem source_semantics (p : Input) (w : Fin p.n → Bool) (kind : TripleBridge.Kind)
    (exact : kind.exact=true) (free : kind.normalized=false) :
    Satisfies p w ↔ TripleBridge.accepts kind p w=true := by
  have localEq (c : Fin (clauseCount p)) :
      ExactlyOne (fun j => (literal p (occurrence c j)).eval w) ↔
        TripleBridge.holds true w (p.tape.get c) = true := by
    rw [triple_exact]
    simp [literal,TripleBridge.holds]
  unfold TripleBridge.accepts
  rw [exact,free]
  have pin : TripleBridge.pin p.n false = [] := by simp [TripleBridge.pin]
  rw [pin]
  simp only [TripleBridge.satisfied,List.all_nil,Bool.and_true,List.all_eq_true]
  constructor
  · intro valid t present
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp present
    exact (localEq i).mp (valid i)
  · intro valid c
    exact (localEq c).mpr (valid _ (List.get_mem _ _))

theorem literal_test (p : Input) (w : Fin p.n → Bool) (i : Fin (occurrenceCount p)) :
    (literal p i).eval w = decide (w (owner p i) = sign p i) := by
  unfold owner sign Literal.eval
  cases e : (literal p i).positive <;> cases b : w (literal p i).index <;> simp [e,b]

def encodeRows (p : Input) (w : Fin p.n → Bool) : Row p → Bool
  | .pick i b => decide (w (owner p i) = b)
  | .filler i => (literal p i).eval w
  | .privateRow g r => MatchingBinaryMinimum.binaryMask (w ((unused p).get g)) r

theorem private_coverage (p : Input) (w : Row p → Bool) (g : Fin (unused p).length) :
    (∀ a k, ExactlyOne (column p w a (.privateVertex g k))) ↔
      MatchingBinaryMinimum.binaryPort.valid (fun r => w (.privateRow g r)) := by
  constructor
  · intro valid a k
    have h := valid a (k.cast (by cases a <;> rfl))
    rw [column_eq_private] at h
    cases a <;> exact h
  · intro valid a k
    rw [column_eq_private]
    cases a with
    | x => exact valid .x k
    | y => exact valid .y k
    | z => exact valid .z k

theorem encode_covered (p : Input) (w : Fin p.n → Bool) (valid : Satisfies p w) :
    Covered p (encodeRows p w) := by
  intro a v
  cases v with
  | occ i =>
    cases a with
    | x =>
      rw [column_eq_x_occ]
      change ExactlyOne (pair _ _)
      rw [pair_exact]
      simp only [encodeRows,literal_test]
      cases a : w (owner p i) <;> cases b : sign p i <;> simp [a,b]
    | y =>
      rw [column_eq_y_occ]
      change ExactlyOne (pair _ _)
      rw [pair_exact]
      simp only [encodeRows]
      cases a : w (owner p i) <;> simp [a]
    | z =>
      rw [column_eq_z_occ]
      change ExactlyOne (pair _ _)
      rw [pair_exact]
      have h := MatchingOccurrenceCycle.owner_next (owner p) (previous (owner p) i)
      rw [next_previous] at h
      simp only [encodeRows,← h]
      cases a : w (owner p (previous (owner p) i)) <;> simp [a]
  | clause c =>
    cases a with
    | x => rw [column_eq_x_clause]; simpa only [encodeRows,literal_test] using valid c
    | y => rw [column_eq_y_clause]; exact valid c
    | z => rw [column_eq_z_clause]; exact valid c
  | privateVertex g k =>
    apply (private_coverage p (encodeRows p w) g).mpr _ a k
    apply (MatchingBinaryMinimum.binary_port_models _).mpr
    exact ⟨w ((unused p).get g),rfl⟩

def freeIndex (p : Input) (v : Fin p.n) (h : v ∈ unused p) : Fin (unused p).length :=
  ⟨(unused p).idxOf v,List.idxOf_lt_length_of_mem h⟩

theorem unused_at_index (p : Input) (v : Fin p.n) (h : v ∈ unused p) :
    (unused p).get (freeIndex p v h) = v := List.getElem_idxOf _

theorem index_of_unused (p : Input) (g : Fin (unused p).length) :
    freeIndex p ((unused p).get g) (List.get_mem _ _) = g := by
  apply Fin.ext
  exact (unused_nodup p).idxOf_getElem g.val g.isLt

def extractFree (p : Input) (w : Row p → Bool) (v : Fin p.n) : Bool :=
  if h : v ∈ unused p then w (.privateRow (freeIndex p v h) 2) else false

def decodeRows (p : Input) (w : Row p → Bool) : Fin p.n → Bool :=
  extract (owner p) (fun i => w (.pick i true)) (extractFree p w)

theorem decode_unused (p : Input) (w : Row p → Bool) (g : Fin (unused p).length) :
    decodeRows p w ((unused p).get g) = w (.privateRow g 2) := by
  have member : (unused p).get g ∈ unused p := List.get_mem _ _
  have none := (unused_iff _ _).mp member
  unfold decodeRows extract extractFree
  rw [dite_eq_right (by omega),dite_eq_left member,index_of_unused]

theorem decode_encode_rows (p : Input) (w : Fin p.n → Bool) : decodeRows p (encodeRows p w) = w := by
  funext v
  have yes : (fun i => encodeRows p w (.pick i true)) = fun i => w (owner p i) := by
    funext i
    change decide (w (owner p i)=true) = _
    cases w (owner p i) <;> rfl
  have free : extractFree p (encodeRows p w) v = w v ∨ v ∉ unused p := by
    by_cases h : v ∈ unused p
    · left
      unfold extractFree
      rw [dite_eq_left h]
      change w ((unused p).get (freeIndex p v h)) = w v
      rw [unused_at_index]
    · exact Or.inr h
  unfold decodeRows
  rw [yes]
  unfold extract
  split
  · rename_i h
    exact congrArg w (MatchingOccurrenceCycle.owner_read (owner p) ⟨v,⟨0,h⟩⟩)
  · rename_i none
    rcases free with eq | absent
    · exact eq
    · exact (absent ((unused_iff p v).mpr (by omega))).elim

theorem covered_closed (p : Input) (w : Row p → Bool) (cover : Covered p w) :
    Closed (owner p) (fun i => w (.pick i true)) (fun i => w (.pick i false)) := by
  intro i
  have y := cover .y (.occ i)
  have z := cover .z (.occ (next (owner p) i))
  rw [column_eq_y_occ] at y
  rw [column_eq_z_occ,previous_next] at z
  exact ⟨(pair_exact _ _).mp y,(pair_exact _ _).mp z⟩

theorem pick_agrees (p : Input) (w : Row p → Bool) (cover : Covered p w)
    (i : Fin (occurrenceCount p)) (b : Bool) :
    encodeRows p (decodeRows p w) (.pick i b) = w (.pick i b) := by
  have closed := covered_closed p w cover
  have yes : decodeRows p w (owner p i) = w (.pick i true) :=
    MatchingOccurrenceCycle.closed_extract _ _ _ closed _ i
  have no := (closed i).1
  simp only [encodeRows,yes]
  cases b <;> cases h : w (.pick i false) <;> simp [no,h]

theorem decode_satisfies (p : Input) (w : Row p → Bool) (cover : Covered p w) : Satisfies p (decodeRows p w) := by
  intro c
  have clause := cover .x (.clause c)
  rw [column_eq_x_clause] at clause
  apply (show (fun j => (literal p (occurrence c j)).eval (decodeRows p w)) =
      (fun j => w (.pick (occurrence c j) (sign p (occurrence c j)))) from by
    funext j
    rw [literal_test]
    exact pick_agrees p w cover _ _) ▸ clause

theorem encode_decode_rows (p : Input) (w : Row p → Bool) (cover : Covered p w) :
    encodeRows p (decodeRows p w) = w := by
  funext r
  cases r with
  | pick i b => exact pick_agrees p w cover i b
  | filler i =>
    have ordered := cover .x (.occ i)
    rw [column_eq_x_occ] at ordered
    have opposite := (pair_exact _ _).mp ordered
    rw [← pick_agrees p w cover i (!(sign p i))] at opposite
    simp only [encodeRows] at opposite
    simp only [encodeRows,literal_test]
    cases a : decodeRows p w (owner p i) <;> cases b : sign p i <;>
      cases c : w (.filler i) <;> simp_all
  | privateRow g r =>
    have valid := (private_coverage p w g).mp (fun a k => cover a (.privateVertex g k))
    obtain ⟨b,same⟩ := (MatchingBinaryMinimum.binary_port_models _).mp valid
    change MatchingBinaryMinimum.binaryMask (decodeRows p w ((unused p).get g)) r = _
    rw [decode_unused]
    have bit : w (.privateRow g 2) = b := congrFun same 2
    rw [bit]
    exact (congrFun same r).symm

def outputMask (p : Input) (src : Fin p.n → Bool) : Fin (output p).rows.length → Bool :=
  fun i => encodeRows p src (maskAt p i)

theorem output_mask_rows (p : Input) (src : Fin p.n → Bool) : rowMask p (outputMask p src) = encodeRows p src := by
  funext r
  simp only [outputMask,rowMask,maskAt_outputIndex]

def reduction (kind : TripleBridge.Kind) (exact : kind.exact=true) (free : kind.normalized=false) :
    ParsimoniousReduction (TripleBridge.sourceProblem kind) MatchingPorts.perfectProblem where
  map p := output p.val
  witnesses p := {
    encode w := ⟨outputMask p.val w.val,(output_valid_iff _ _).mpr (by
      exact (output_mask_rows p.val w.val).symm ▸
        encode_covered _ _ ((source_semantics _ _ kind exact free).mpr w.property))⟩
    decode w := ⟨decodeRows p.val (rowMask p.val w.val),
      (source_semantics _ _ kind exact free).mp (decode_satisfies _ _ ((output_valid_iff _ _).mp w.property))⟩
    decode_encode w := Subtype.ext (by
      change decodeRows _ (rowMask _ (outputMask _ _)) = _
      exact (congrArg (decodeRows p.val) (output_mask_rows p.val w.val)).trans (decode_encode_rows p.val w.val))
    encode_decode w := Subtype.ext (by
      change outputMask p.val (decodeRows p.val (rowMask p.val w.val)) = w.val
      funext i
      unfold outputMask
      rw [encode_decode_rows _ _ ((output_valid_iff _ _).mp w.property)]
      simp only [rowMask,outputIndex_maskAt])
  }

end NPFormal.ExactOneMatching
