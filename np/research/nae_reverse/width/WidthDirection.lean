import NPFormal.CanonicalColumns
import NPFormal.FiniteRegions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeWidth
open NPFormal FiniteRegions
abbrev Bits (n : Nat) := Fin n → Bool

variable {n : Nat} {W : Type}

/-- A one-port row may read the entire private state. A two-port row is
free when its signed ports differ. Otherwise it excludes one private
signal value. -/
inductive Row (n : Nat) (W : Type)
  | unary (i : Fin n) (p : Bool → W → Bool)
  | pair (i j : Fin n) (ne : i≠j) (twist : Bool) (p : W → Bool)

def holds (x : Bits n) (w : W) : Row n W → Bool
  | .unary i p => p (x i) w
  | .pair i j _ t p => (x i != (x j ^^ t)) || (x i != p w)

def free (x : Bits n) : Row n W → Bool
  | .unary .. => false
  | .pair i j _ t _ => x i != (x j ^^ t)

/-- At a boundary word maximizing the number of free pairs, give each
free row one parity check. Freeze one endpoint of every other row. -/
def key (x y : Bits n) : Row n W → Bool
  | .unary i _ => y i
  | .pair i j _ t _ => if x i != (x j ^^ t) then y i ^^ y j else y i

def freeze (x : Bits n) (r : Row n W) (d : Bits n) : Prop :=
  match r with
  | .unary i _ => d i=false
  | .pair i j _ t _ => d i=d j ∧ (d i=true → (x i != (x j ^^ t))=true)

def move (x d : Bits n) : Bits n := fun i => x i ^^ d i

theorem pairLocal : ∀ a b t u v s z : Bool,
    (if a != (b ^^ t) then u ^^ v else u) =
    (if a != (b ^^ t) then s ^^ z else s) →
    let i := u ^^ s
    let j := v ^^ z
    let f := a != (b ^^ t)
    let g := (a ^^ i) != ((b ^^ j) ^^ t)
    indicator f ≤ indicator g ∧
      (indicator f=indicator g → i=j ∧ (i=true → f=true)) := by decide

theorem localLaw (x y z : Bits n) (r : Row n W) (h : key x y r=key x z r) :
    indicator (free x r)≤indicator (free (move x (move y z)) r) ∧
    (indicator (free x r)=indicator (free (move x (move y z)) r) → freeze x r (move y z)) := by
  cases r with
  | unary i p =>
    change y i=z i at h
    simp [free,freeze,move,h]
  | pair i j _ t _ => exact pairLocal (x i) (x j) t (y i) (y j) (z i) (z j) h

theorem peak {A : Type} (score : A → Nat) (xs : List A) (base : A) :
    ∃ x,score base≤score x ∧ ∀ y∈xs,score y≤score x := by
  induction xs generalizing base with
  | nil => exact ⟨base,Nat.le_refl _,by simp⟩
  | cons a xs ih =>
    let b := if score base≤score a then a else base
    obtain ⟨x,h,high⟩ := ih b
    have both : score base≤score x ∧ score a≤score x := by
      unfold b at h
      split at h <;> omega
    exact ⟨x,both.1,by
      intro y m
      rcases List.mem_cons.mp m with rfl|seen
      · exact both.2
      · exact high _ seen⟩

theorem collide {m : Nat} (small : m<n) (f : Bits n → Bits m) :
    ∃ y z,y≠z ∧ f y=f z := by
  apply Classical.byContradiction
  intro no
  have inj (a b : Bits n) (ne : a≠b) (e : f a=f b) := no ⟨a,b,ne,e⟩
  have nd : ((CanonicalColumns.columns n).values.map f).Nodup :=
    (CanonicalColumns.columns n).nodup.map f (fun a b ne eq => inj a b ne eq)
  have h := nd.length_le_of_subset (l₂:=(CanonicalColumns.columns m).values)
    (fun x _ => (CanonicalColumns.columns m).complete x)
  rw [List.length_map,CanonicalColumns.columns_length,CanonicalColumns.columns_length] at h
  exact Nat.not_lt_of_ge h (Nat.pow_lt_pow_right (by decide : 1<2) small)

theorem direction (rs : List (Row n W)) (small : rs.length<n) :
    ∃ x d : Bits n,(∃ j,d j=true) ∧ ∀ r∈rs,freeze x r d := by
  let score (x : Bits n) := mass rs (fun r => indicator (free x r))
  obtain ⟨x,_,top⟩ := peak score (CanonicalColumns.columns n).values (fun _ => false)
  let code (y : Bits n) : Bits rs.length := fun i => key x y (rs.get i)
  obtain ⟨y,z,diff,same⟩ := collide small code
  let d := move y z
  have changes : ∃ j,d j=true := by
    apply Classical.byContradiction
    intro no
    apply diff
    funext j
    have neq : d j≠true := fun eq => no ⟨j,eq⟩
    simp [d,move] at neq
    exact neq
  have laws (r : Row n W) (mem : r∈rs) := localLaw x y z r (by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact congrFun same i)
  have le (r : Row n W) (mem : r∈rs) := (laws r mem).1
  have ge := top (move x d) ((CanonicalColumns.columns n).complete _)
  have eq : score x=score (move x d) := Nat.le_antisymm (mass_le _ _ _ le) ge
  exact ⟨x,d,changes,fun r h => (laws _ h).2 (mass_equal _ _ _ le eq _ h)⟩

end NaeWidth
