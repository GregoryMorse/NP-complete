import Init.Omega

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AnchorHeight

def Walk {V : Type} (last : Nat) (arc : V → V → Prop) (f : Fin (last+1) → V) : Prop :=
  ∀ i j, j.val=i.val+1 → arc (f i) (f j)

theorem walk_gap {V : Type} {last : Nat} {arc : V → V → Prop} {height : V → Nat}
    (increases : ∀ {a b}, arc a b → height a<height b)
    {f : Fin (last+1) → V} (walk : Walk last arc f)
    (d : Nat) (i j : Fin (last+1)) (gap : j.val=i.val+d) :
    height (f i)+d≤height (f j) := by
  induction d generalizing j with
  | zero =>
    have same : j=i := Fin.ext (by omega)
    subst j
    simp
  | succ d ih =>
    let previous : Fin (last+1) := ⟨i.val+d, by have h := j.isLt; omega⟩
    have lower := ih previous rfl
    have upper := increases (walk previous j (by exact gap))
    omega

theorem walk_heights {V : Type} {last : Nat} {arc : V → V → Prop} {height : V → Nat}
    (bounded : ∀ v, height v≤last)
    (increases : ∀ {a b}, arc a b → height a<height b)
    {f : Fin (last+1) → V} (walk : Walk last arc f) (i : Fin (last+1)) :
    height (f i)=i.val := by
  let finish : Fin (last+1) := ⟨last, Nat.lt_succ_self last⟩
  let start : Fin (last+1) := ⟨0, Nat.zero_lt_succ last⟩
  have back := walk_gap (arc:=arc) (height:=height) increases walk (last-i.val) i finish (by
    change last=i.val+(last-i.val)
    have index := i.isLt
    omega)
  have front := walk_gap (arc:=arc) (height:=height) increases walk i.val start i (by simp [start])
  have cap := bounded (f finish)
  omega

/-- A full-height walk stays on the path when a unit step cannot enter
    the path from another vertex, and only the path reaches the top. -/
theorem stays_anchored {V : Type} {last : Nat} {arc : V → V → Prop} {height : V → Nat}
    (bounded : ∀ v, height v≤last)
    (increases : ∀ {a b}, arc a b → height a<height b)
    (anchored : V → Prop)
    (at_top : ∀ v, height v=last → anchored v)
    (unit_into_anchor : ∀ {a b}, arc a b → height b=height a+1 → anchored b → anchored a)
    {f : Fin (last+1) → V} (walk : Walk last arc f) (i : Fin (last+1)) : anchored (f i) := by
  have height_of := walk_heights (arc:=arc) bounded increases walk
  have backward : ∀ d (j : Fin (last+1)), j.val+d=last → anchored (f j) := by
    intro d
    induction d with
    | zero =>
      intro j finished
      apply at_top
      rw [height_of]
      omega
    | succ d ih =>
      intro j before
      let after : Fin (last+1) := ⟨j.val+1,by omega⟩
      have on_path : anchored (f after) := ih after (by
        change j.val+1+d=last
        omega)
      apply unit_into_anchor (walk j after rfl) ?_ on_path
      rw [height_of after,height_of j]
  exact backward (last-i.val) i (by have bound := i.isLt; omega)

theorem anchors_fixed {V : Type} {last : Nat} {arc : V → V → Prop} {height : V → Nat}
    (bounded : ∀ v, height v≤last)
    (increases : ∀ {a b}, arc a b → height a<height b)
    (anchored : V → Prop)
    (at_top : ∀ v, height v=last → anchored v)
    (unit_into_anchor : ∀ {a b}, arc a b → height b=height a+1 → anchored b → anchored a)
    (anchor : Fin (last+1) → V)
    (unique : ∀ i v, anchored v → height v=i.val → v=anchor i)
    {f : Fin (last+1) → V} (walk : Walk last arc f) (i : Fin (last+1)) : f i=anchor i :=
  unique i (f i) (stays_anchored (arc:=arc) bounded increases anchored at_top unit_into_anchor walk i)
    (walk_heights (arc:=arc) bounded increases walk i)


end NPFormal.AnchorHeight
