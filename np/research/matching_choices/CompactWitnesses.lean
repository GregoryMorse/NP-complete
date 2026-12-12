import CompactPalette
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace MatchingChoices
open NPFormal NPFormal.ExactOneMatching
open NPFormal.MatchingPorts (Axis Perfect)
open NPFormal.PermutationMatrix (ExactlyOne)
open NPFormal.MatchingOccurrenceCycle (next previous)

variable (p : Input) (d : Mode)

def extras (w : Assignment p) (t : Bool) : Extras p d :=
  fun i => if h : i.val < (unused p).length then w ((unused p).get ⟨i.val,h⟩) else t

def auxIndex (h : d ≠ .decision) (i : Fin (unused p).length) : Block p d :=
  ⟨i.val,by have := i.isLt; simp [blocks,h]; omega⟩

def restore (b : Extras p d) (v : Fin p.n) : Bool :=
  if h : d ≠ .decision ∧ v ∈ unused p then b (auxIndex p d h.1 (freeIndex p v h.2))
  else false

def readAssignment (f : Palette p) (b : Extras p d) : Assignment p :=
  MatchingOccurrenceCycle.extract (owner p) (fun i => value p i (f i)) (restore p d b)

theorem used (f : Palette p) (b : Extras p d) (ok : consistent p f) :
    Agrees p f (readAssignment p d f b) := by
  let bit := fun i => value p i (f i)
  have closed : MatchingOccurrenceCycle.Closed (owner p) bit (fun i => !(bit i)) := by
    intro i
    exact ⟨by simp,by simpa only [Bool.not_not] using ok i⟩
  intro i
  exact (MatchingOccurrenceCycle.closed_extract _ _ _ closed _ i).symm

theorem unused_bit (f : Palette p) (b : Extras p d) (h : d ≠ .decision)
    (i : Fin (unused p).length) :
    readAssignment p d f b ((unused p).get i) = b (auxIndex p d h i) := by
  have mem : (unused p).get i ∈ unused p := List.get_mem ..
  have nz := (unused_iff _ _).mp mem
  unfold readAssignment MatchingOccurrenceCycle.extract restore
  rw [dite_eq_right (by omega),dite_eq_left ⟨h,mem⟩,index_of_unused]

theorem recover (f : Palette p) (w : Assignment p) (t : Bool) (h : d ≠ .decision)
    (ok : Agrees p f w) : readAssignment p d f (extras p d w t) = w := by
  funext v
  by_cases mem : v ∈ unused p
  · have eq := unused_bit p d f (extras p d w t) h (freeIndex p v mem)
    rw [unused_at_index] at eq
    rw [eq,extras,dite_eq_left (show (auxIndex p d h (freeIndex p v mem)).val < (unused p).length from
      (freeIndex p v mem).isLt)]
    exact congrArg w (unused_at_index p v mem)
  · have nz := mt (unused_iff p v).mpr mem
    unfold readAssignment MatchingOccurrenceCycle.extract
    rw [dite_eq_left (by omega)]
    dsimp only
    rw [ok,MatchingOccurrenceCycle.owner_read (owner p)]

def readTag (f : Palette p) (b : Extras p d) : Bool :=
  if hs : d = .strict then
    if live : 0 < clauseCount p then tag (localWord p f ⟨0,live⟩)
    else b ⟨(unused p).length,by
      have empty : clauseCount p = 0 := by omega
      simp [blocks,wide,hs,empty]⟩
  else false

theorem tagged (f : Palette p) (b : Extras p d) (c : Cl p) (hc : wide d c.val = true) :
    readTag p d f b = tag (localWord p f c) := by
  simp [wide] at hc
  have live : 0 < clauseCount p := by have := c.isLt; omega
  rw [readTag,dite_eq_left hc.1,dite_eq_left live,show (⟨0,live⟩ : Cl p) = c from Fin.ext hc.2.symm]

theorem extra_recovery (f : Palette p) (b : Extras p d) :
    extras p d (readAssignment p d f b) (readTag p d f b) = b := by
  funext i
  have bound := i.isLt
  have keep : d ≠ .decision := by intro bad; simp [blocks,bad] at bound
  have less : i.val < (unused p).length + (wide d (clauseCount p)).toNat := by
    apply Nat.lt_of_lt_of_eq bound
    exact ite_eq_right keep
  unfold extras
  split
  · rename_i h
    exact unused_bit p d f b keep ⟨i.val,h⟩
  · rename_i ge
    have eq : wide d (clauseCount p) = true := by
      cases h : wide d (clauseCount p)
      · have : (wide d (clauseCount p)).toNat = 0 := by simp [h]
        omega
      · rfl
    have one : (wide d (clauseCount p)).toNat = 1 := by simp [eq]
    have last : (unused p).length = i.val := by omega
    have ok : d = .strict ∧ clauseCount p = 0 := by simpa [wide] using eq
    rw [readTag,dite_eq_left ok.1,dite_eq_right (by omega)]
    exact congrArg b (Fin.ext last)

def pack (w : Assignment p) (t : Bool) : Bits p d :=
  flatten p d (paint p d (color p d w t) (extras p d w t))

def decode (y : Bits p d) : Assignment p :=
  readAssignment p d (readColor p d (expand p d y)) (readFree p d (expand p d y))

def digit (y : Bits p d) : Bool :=
  readTag p d (readColor p d (expand p d y)) (readFree p d (expand p d y))

theorem forward (w : Assignment p) (t : Bool) (h : Satisfies p w) :
    (target p d).valid (pack p d w t) ∧
    (d ≠ .decision → decode p d (pack p d w t) = w) ∧
    (d = .strict → digit p d (pack p d w t) = t) := by
  obtain ⟨allowed,agrees,read⟩ := put p d w t h
  obtain ⟨ok,hits⟩ := (legal p d _ (extras p d w t)).mpr ⟨allowed,coherent p _ _ agrees⟩
  have eq := expand_flatten _ _ _ ok
  simp only [pack,valid,decode,digit,eq,color_paint,free_paint]
  refine ⟨hits,fun keep => recover p d _ _ _ keep agrees,?_⟩
  intro strict
  by_cases pos : 0 < clauseCount p
  · rw [readTag,dite_eq_left strict,dite_eq_left pos,word_color,read]
    simp [wide,strict]
  · rw [readTag,dite_eq_left strict,dite_eq_right pos]
    simp [extras]

theorem reverse (w : Bits p d) (hw : (target p d).valid w) :
    Satisfies p (decode p d w) ∧ pack p d (decode p d w) (digit p d w) = w := by
  let f := readColor p d (expand p d w)
  let b := readFree p d (expand p d w)
  have hits := (valid p d _).mp hw
  have eq : paint p d f b = expand p d w := paint_read _ _ _ hits
  have good := (legal p d f b).mp (by rw [eq]; exact ⟨present p d w,hits⟩)
  obtain ⟨sat,pal⟩ := get p d f _ (used p d f b good.2) good.1 _ (tagged p d f b)
  refine ⟨sat,?_⟩
  change flatten p d (paint p d (color p d (readAssignment p d f b) (readTag p d f b))
    (extras p d (readAssignment p d f b) (readTag p d f b))) = _
  rw [pal,extra_recovery,eq,flatten_expand]

end MatchingChoices
