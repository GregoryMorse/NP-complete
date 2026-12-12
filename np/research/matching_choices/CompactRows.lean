import CompactLayout
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace MatchingChoices
open NPFormal NPFormal.ExactOneMatching
open NPFormal.MatchingPorts (Axis Perfect)
open NPFormal.PermutationMatrix (ExactlyOne)
open NPFormal.MatchingOccurrenceCycle (next previous)

abbrev Columns (p : Input) (d : Mode) := Port p d → Bool
abbrev Bits (p : Input) (d : Mode) := Fin (target p d).rows.length → Bool

variable (p : Input) (d : Mode)

def Present (w : Columns p d) : Prop := ∀ r, w r = true → r ∈ tape p d

def Hits (w : Columns p d) : Prop :=
  ∀ a v, ExactlyOne (fun r => decide (dest p d a r = v) && w r)

def row (j : Fin (target p d).rows.length) : Port p d :=
  (tape p d).get (j.cast (List.length_map ..))

theorem row_mem (j : Fin (target p d).rows.length) : row p d j ∈ tape p d := List.get_mem ..

def locate (r : Port p d) (h : r ∈ tape p d) : Fin (target p d).rows.length :=
  (⟨(tape p d).idxOf r,List.idxOf_lt_length_of_mem h⟩ : Fin (tape p d).length).cast
    (List.length_map ..).symm

@[simp] theorem row_locate (r : Port p d) (h : r ∈ tape p d) : row p d (locate p d r h) = r :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem h)

@[simp] theorem locate_row (i : Fin (target p d).rows.length) :
    locate p d (row p d i) (row_mem p d i) = i := by
  apply Fin.ext
  exact (unique p d).idxOf_getElem _ (i.cast (List.length_map ..)).isLt

def expand (w : Bits p d) : Columns p d :=
  fun r => if h : r ∈ tape p d then w (locate p d r h) else false

def flatten (w : Columns p d) : Bits p d := fun j => w (row p d j)

theorem present (w : Bits p d) : Present p d (expand p d w) := by
  intro r h
  unfold expand at h
  split at h
  · assumption
  · contradiction

@[simp] theorem on_row (w : Bits p d) (j : Fin (target p d).rows.length) :
    expand p d w (row p d j) = w j := by
  rw [expand,dite_eq_left (row_mem p d j),locate_row]

@[simp] theorem flatten_expand (w : Bits p d) : flatten p d (expand p d w) = w :=
  funext (on_row p d w)

theorem expand_flatten (w : Columns p d) (h : Present p d w) : expand p d (flatten p d w) = w := by
  funext r
  unfold expand flatten
  split
  · rw [row_locate]
  · rename_i no
    cases hw : w r
    · rfl
    · exact (no (h r hw)).elim

theorem axis_order (a : Axis) :
    MatchingPorts.size (order p d) (order p d) (order p d) a = order p d := by cases a <;> rfl

def vertexId (a : Axis) (v : Node p d) := (number p d v).cast (axis_order p d a).symm

theorem column_eq (a : Axis) (v : Node p d) (j : Fin (target p d).rows.length) :
    (target p d).layout.position a j = vertexId p d a v ↔ dest p d a (row p d j) = v := by
  have get : (target p d).rows.get j = triple p d (row p d j) := by
    change ((tape p d).map (triple p d))[j.val]'j.isLt = _
    rw [List.getElem_map]
    rfl
  change MatchingPorts.coordinate a ((target p d).rows.get j) = _ ↔ _
  rw [get]
  have eq (x y : Node p d) : number p d x = number p d y ↔ x = y :=
    ⟨number_inj p d x y,congrArg _⟩
  cases a <;> exact eq _ _

theorem valid (w : Bits p d) : (target p d).valid w ↔ Hits p d (expand p d w) := by
  have equiv (a : Axis) (v : Node p d) :
      ExactlyOne (fun j => decide ((target p d).layout.position a j = vertexId p d a v) && w j) ↔
      ExactlyOne (fun r => decide (dest p d a r = v) && expand p d w r) := by
    apply one_along (row p d)
    · intro i
      rw [on_row]
      apply congrArg (· && w i)
      have same := column_eq p d a v i
      exact Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true (same.mp (of_decide_eq_true h)),
        fun h => decide_eq_true (same.mpr (of_decide_eq_true h))⟩
    · intro i j h
      have e := congrArg (fun r => (tape p d).idxOf r) h
      exact (locate_row p d i).symm.trans ((Fin.ext e).trans (locate_row p d j))
    · intro r hr
      have mem := present p d w r (Bool.and_eq_true_iff.mp hr).2
      exact ⟨locate p d r mem,row_locate ..⟩
  constructor
  · intro ok a v
    exact (equiv a v).mp (ok a _)
  · intro ok a i
    obtain ⟨v,hv⟩ := number_onto p d (i.cast (axis_order p d a))
    have same : vertexId p d a v = i := Fin.ext (congrArg (fun v : Fin (order p d) => v.val) hv)
    exact same ▸ (equiv a v).mpr (ok a v)

abbrev Palette (p : Input) := Occ p → Color
abbrev Extras (p : Input) (d : Mode) := Block p d → Bool

def paint (f : Palette p) (b : Extras p d) : Columns p d
  | .inl (i,x) => decide (f i = x)
  | .inr (g,r) => MatchingBinaryMinimum.binaryMask (b g) r

def readColor (w : Columns p d) (i : Occ p) : Color :=
  if w (.inl (i,0)) then 0 else if w (.inl (i,1)) then 1 else 2

def readFree (w : Columns p d) (g : Block p d) := w (.inr (g,2))

@[simp] theorem color_paint (f : Palette p) (b : Extras p d) :
    readColor p d (paint p d f b) = f := by
  funext i
  have fact : ∀ x : Color, (if decide (x=0) then 0 else if decide (x=1) then 1 else 2 : Color) = x := by decide
  exact fact (f i)

@[simp] theorem free_paint (f : Palette p) (b : Extras p d) :
    readFree p d (paint p d f b) = b := rfl

theorem on_private (w : Columns p d) (g : Block p d) :
    (∀ a k, ExactlyOne (fun r => decide (dest p d a r = .inr (g,k)) && w r)) ↔
      MatchingBinaryMinimum.binaryPort.valid (fun r => w (.inr (g,r))) := by
  have equiv (a : Axis) (k : Fin 2) :
      ExactlyOne (fun r => decide (privateCoordinate a r = k) && w (.inr (g,r))) ↔
      ExactlyOne (fun r => decide (dest p d a r = .inr (g,k)) && w r) := by
    apply one_along (fun r => Sum.inr (g,r))
    · intro i
      cases a <;> simp [dest]
    · intro i j h
      exact (Prod.mk.inj (Sum.inr.inj h)).2
    · rintro (⟨i,x⟩ | ⟨h,i⟩) hit
      · cases a <;> simp [dest] at hit
      · have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
        have same : h = g := by cases a <;> exact (Prod.mk.inj (Sum.inr.inj eq)).1
        exact ⟨i,by rw [same]⟩
  constructor
  · intro hits a k
    cases a with
    | x => exact (equiv .x k).mpr (hits .x k)
    | y => exact (equiv .y k).mpr (hits .y k)
    | z => exact (equiv .z k).mpr (hits .z k)
  · intro ok a k
    apply (equiv a k).mp
    cases a with
    | x => exact ok .x k
    | y => exact ok .y k
    | z => exact ok .z k

theorem on_y (w : Columns p d) (hw : Hits p d w) (i : Occ p) :
    ExactlyOne (fun x => w (.inl (i,x))) := by
  refine (one_along (fun x => Sum.inl (i,x)) _ _ ?_ ?_ ?_).mpr (hw .y (.inl i))
  · intro x
    simp [dest]
  · intro j k h
    exact (Prod.mk.inj (Sum.inl.inj h)).2
  · rintro (⟨j,x⟩ | ⟨g,r⟩) hit <;> simp [dest] at hit
    exact ⟨x,by rw [hit.1]⟩

theorem paint_read (w : Columns p d) (hw : Hits p d w) :
    paint p d (readColor p d w) (readFree p d w) = w := by
  funext t
  rcases t with ⟨i,x⟩ | ⟨g,r⟩
  · obtain ⟨⟨y,hy⟩,one⟩ := on_y p d w hw i
    have eq (z : Color) : w (.inl (i,z)) = decide (y = z) :=
      Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true (one _ _ hy h),fun h => of_decide_eq_true h ▸ hy⟩
    have read : readColor p d w i = y := by
      unfold readColor
      rw [eq,eq]
      exact (show ∀ x : Color, (if decide (x=0) then 0 else if decide (x=1) then 1 else 2 : Color) = x
        by decide) y
    simp only [paint,read,eq]
  · have bin := (on_private p d w g).mp (fun a k => hw a (.inr (g,k)))
    obtain ⟨b,hb⟩ := (MatchingBinaryMinimum.binary_port_models _).mp bin
    have bit : readFree p d w g = b := congrFun hb 2
    simp only [paint,bit]
    exact (congrFun hb r).symm

end MatchingChoices
