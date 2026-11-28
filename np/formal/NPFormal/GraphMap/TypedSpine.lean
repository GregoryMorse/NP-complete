import NPFormal.Witness
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.TypedSpine

inductive Slot (s : Nat) (V : Fin s → Type) where
  | anchor (i : Fin (s+3))
  | value (i : Fin s) (v : V i)

abbrev Links {s : Nat} (V : Fin s → Type) := ∀ i j : Fin s, V i → V j → Prop

def Edge {s : Nat} {V : Fin s → Type} (links : Links V) : Slot s V → Slot s V → Prop
  | .anchor i,.anchor j => j.val=i.val+1
  | .anchor i,.value j _ => i.val=j.val
  | .value i _,.anchor j => j.val=i.val+3
  | .value i a,.value j b => i.val<j.val ∧ links i j a b

def level {s : Nat} {V : Fin s → Type} : Slot s V → Nat
  | .anchor i => i.val
  | .value i _ => i.val+1

def OnSpine {s : Nat} {V : Fin s → Type} : Slot s V → Prop
  | .anchor _ => True
  | .value _ _ => False

theorem level_limit {s : Nat} {V : Fin s → Type} (node : Slot s V) : level node≤s+2 := by
  cases node with
  | anchor i => exact Nat.le_of_lt_succ i.isLt
  | value i _ => have h := i.isLt; simp only [level]; omega

theorem increase {s : Nat} {V : Fin s → Type} {links : Links V} {a b : Slot s V}
    (edge : Edge links a b) : level a<level b := by
  cases a <;> cases b <;> simp only [Edge,level] at edge ⊢ <;> omega

theorem unit_into_spine {s : Nat} {V : Fin s → Type} {links : Links V} {a b : Slot s V}
    (edge : Edge links a b) (unit : level b=level a+1) (on : OnSpine b) : OnSpine a := by
  cases a <;> cases b <;> simp only [Edge,level,OnSpine] at edge unit on ⊢ <;> omega

def Walk {s : Nat} {V : Fin s → Type} (links : Links V) (f : Fin (s+3) → Slot s V) : Prop :=
  ∀ i j,j.val=i.val+1 → Edge links (f i) (f j)

theorem walk_gap {s : Nat} {V : Fin s → Type} {links : Links V} {f : Fin (s+3) → Slot s V}
    (walk : Walk links f) (d : Nat) (i j : Fin (s+3)) (gap : j.val=i.val+d) :
    level (f i)+d≤level (f j) := by
  induction d generalizing j with
  | zero =>
    have same : j=i := Fin.ext (by omega)
    subst j
    simp
  | succ d ih =>
    let prev : Fin (s+3) := ⟨i.val+d,by have h := j.isLt; omega⟩
    have left := ih prev rfl
    have right := increase (walk prev j (by exact gap))
    omega

theorem walk_levels {s : Nat} {V : Fin s → Type} {links : Links V} {f : Fin (s+3) → Slot s V}
    (walk : Walk links f) (i : Fin (s+3)) : level (f i)=i.val := by
  let last : Fin (s+3) := ⟨s+2,by omega⟩
  have right := walk_gap walk (s+2-i.val) i last (by
    change s+2=i.val+(s+2-i.val)
    have bound := i.isLt
    omega)
  have left := walk_gap walk i.val 0 i (by simp)
  have cap := level_limit (f last)
  have index := i.isLt
  omega

theorem walk_on_spine {s : Nat} {V : Fin s → Type} {links : Links V} {f : Fin (s+3) → Slot s V}
    (walk : Walk links f) (i : Fin (s+3)) : OnSpine (f i) := by
  have reverse : ∀ d (j : Fin (s+3)), j.val+d=s+2 → OnSpine (f j) := by
    intro d
    induction d with
    | zero =>
      intro j endAt
      have height := walk_levels walk j
      cases shape : f j with
      | anchor _ => trivial
      | value k _ =>
        rw [shape] at height
        change k.val+1=j.val at height
        have bound := k.isLt
        omega
    | succ d ih =>
      intro j atDistance
      let next : Fin (s+3) := ⟨j.val+1,by omega⟩
      have after : OnSpine (f next) := ih next (by
        change j.val+1+d=s+2
        omega)
      apply unit_into_spine (walk j next rfl) _ after
      rw [walk_levels walk j,walk_levels walk next]
  exact reverse (s+2-i.val) i (by have h := i.isLt; omega)

theorem anchors_fixed {s : Nat} {V : Fin s → Type} {links : Links V}
    {f : Fin (s+3) → Slot s V} (walk : Walk links f) (i : Fin (s+3)) :
    f i=.anchor i := by
  have location := walk_on_spine walk i
  have height := walk_levels walk i
  cases shape : f i with
  | anchor j =>
    rw [shape] at height
    exact congrArg Slot.anchor (Fin.ext height)
  | value j v =>
    rw [shape] at location
    exact False.elim location

def start {s : Nat} (i : Fin s) : Fin (s+3) := ⟨i.val,by have h := i.isLt; omega⟩
def finish {s : Nat} (i : Fin s) : Fin (s+3) := ⟨i.val+3,by have h := i.isLt; omega⟩

def readBlock {s : Nat} {V : Fin s → Type} {links : Links V} (i : Fin s) (x : Slot s V)
    (enter : Edge links (.anchor (start i)) x) (leave : Edge links x (.anchor (finish i))) :
    {v : V i // x=.value i v} := by
  cases x with
  | anchor j =>
    simp only [Edge,start,finish] at enter leave
    exact False.elim (by omega)
  | value j v =>
    change i.val=j.val at enter
    have equal : j=i := Fin.ext enter.symm
    subst j
    exact ⟨v,rfl⟩

end NPFormal.TypedSpine
