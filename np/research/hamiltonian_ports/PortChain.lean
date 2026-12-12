import PortTraversal
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortChain
open PortTraversal

def approach {V : Type} {arc : V → V → Prop} (t : Tour arc) (toRight : Bool) (l a b r : V) : Prop :=
  if toRight then t.nextOf l=a ∧ t.nextOf b=r else t.nextOf r=b ∧ t.nextOf a=l

def middle {V : Type} {arc : V → V → Prop} (t : Tour arc) (toRight via : Bool) (a b c : V) : Prop :=
  if toRight then
    if via then t.nextOf a=c ∧ t.nextOf c=b else t.nextOf a=b
  else
    if via then t.nextOf b=c ∧ t.nextOf c=a else t.nextOf b=a

def localSpec {V : Type} (arc : V → V → Prop) (positive : Bool) (l a b r c : V) : Prop :=
  if positive then Slot arc l a b r c else Slot arc r b a l c

def omittedBypass {V : Type} (arc : V → V → Prop) (positive : Bool) (a b : V) : Prop :=
  if positive then ¬arc a b else ¬arc b a

theorem touching_flip {V : Type} {arc : V → V → Prop} (t : Tour arc) (u v : V) :
    touching t u v ↔ touching t v u := Or.comm

theorem exact_local {V : Type} {arc : V → V → Prop} (t : Tour arc) (positive : Bool) {l a b r c : V}
    (spec : localSpec arc positive l a b r c) (left : touching t l a) (right : touching t b r)
    (noBypass : omittedBypass arc positive a b) :
    ∃ dir : Bool, approach t dir l a b r ∧ middle t dir (dir == positive) a b c := by
  cases positive
  · have x := mandatory_slot t (show Slot arc r b a l c from spec)
        ((touching_flip t b r).mp right) ((touching_flip t l a).mp left) noBypass
    rcases x with ⟨first,toC,fromC,last⟩|⟨first,bypass,last⟩
    · exact ⟨false,⟨first,last⟩,⟨toC,fromC⟩⟩
    · exact ⟨true,⟨first,last⟩,bypass⟩
  · have x := mandatory_slot t (show Slot arc l a b r c from spec) left right noBypass
    rcases x with ⟨first,toC,fromC,last⟩|⟨first,bypass,last⟩
    · exact ⟨true,⟨first,last⟩,⟨toC,fromC⟩⟩
    · exact ⟨false,⟨first,last⟩,bypass⟩

theorem optional_local {V : Type} {arc : V → V → Prop} (t : Tour arc) (positive : Bool) {l a b r c : V}
    (spec : localSpec arc positive l a b r c) (left : touching t l a) (right : touching t b r) :
    ∃ dir via : Bool, approach t dir l a b r ∧ middle t dir via a b c ∧ (via=true → dir=positive) := by
  cases positive
  · have x := slot t (show Slot arc r b a l c from spec)
        ((touching_flip t b r).mp right) ((touching_flip t l a).mp left)
    rcases x with ⟨first,last,bypass|⟨toC,fromC⟩⟩|⟨first,bypass,last⟩
    · exact ⟨false,false,⟨first,last⟩,bypass,by decide⟩
    · exact ⟨false,true,⟨first,last⟩,⟨toC,fromC⟩,by decide⟩
    · exact ⟨true,false,⟨first,last⟩,bypass,by decide⟩
  · have x := slot t (show Slot arc l a b r c from spec) left right
    rcases x with ⟨first,last,bypass|⟨toC,fromC⟩⟩|⟨first,bypass,last⟩
    · exact ⟨true,false,⟨first,last⟩,bypass,by decide⟩
    · exact ⟨true,true,⟨first,last⟩,⟨toC,fromC⟩,by decide⟩
    · exact ⟨false,false,⟨first,last⟩,bypass,by decide⟩

theorem agreement {V : Type} {arc : V → V → Prop} (t : Tour arc) {l a b guard c d r : V}
    (d₁ d₂ : Bool) (distinct : b≠c)
    (first : approach t d₁ l a b guard) (second : approach t d₂ guard c d r) : d₁=d₂ := by
  cases d₁ <;> cases d₂
  · rfl
  · exact (distinct (first.1.symm.trans second.1)).elim
  · have left := (t.prev_iff_next b guard).mpr first.2
    have right := (t.prev_iff_next c guard).mpr second.2
    exact (distinct (left.symm.trans right)).elim
  · rfl

structure Row (V : Type) (n : Nat) where
  guardAt : Fin (n+1) → V
  leftPort : Fin n → V
  rightPort : Fin n → V
  clauseAt : Fin n → V
  positive : Fin n → Bool
  separator : ∀ i : Fin (n-1),
    rightPort ⟨i.val,by have := i.isLt; omega⟩ ≠ leftPort ⟨i.val+1,by have := i.isLt; omega⟩

def Row.approach {V : Type} {arc : V → V → Prop} {n : Nat} (row : Row V n) (t : Tour arc)
    (dir : Bool) (i : Fin n) : Prop :=
  PortChain.approach t dir (row.guardAt i.castSucc) (row.leftPort i) (row.rightPort i) (row.guardAt i.succ)

def Row.middle {V : Type} {arc : V → V → Prop} {n : Nat} (row : Row V n) (t : Tour arc)
    (dir via : Bool) (i : Fin n) : Prop :=
  PortChain.middle t dir via (row.leftPort i) (row.rightPort i) (row.clauseAt i)

def Row.spec {V : Type} {arc : V → V → Prop} {n : Nat} (row : Row V n) (t : Tour arc) : Prop :=
  ∀ i, localSpec arc (row.positive i) (row.guardAt i.castSucc) (row.leftPort i) (row.rightPort i)
      (row.guardAt i.succ) (row.clauseAt i) ∧
    touching t (row.guardAt i.castSucc) (row.leftPort i) ∧ touching t (row.rightPort i) (row.guardAt i.succ)

theorem direction_constant {V : Type} {arc : V → V → Prop} {n : Nat} (row : Row V n) (t : Tour arc)
    (dirs : Fin n → Bool) (points : ∀ i,row.approach t (dirs i) i) : ∃ d,∀ i,dirs i=d := by
  by_cases positive : 0<n
  · let zero : Fin n := ⟨0,positive⟩
    refine ⟨dirs zero,?_⟩
    have same : ∀ k (bound : k<n), dirs ⟨k,bound⟩=dirs zero := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro bound
        let a : Fin n := ⟨k,by omega⟩
        let b : Fin n := ⟨k+1,bound⟩
        have adjacent : a.succ=b.castSucc := Fin.ext rfl
        have sep := row.separator ⟨k,by omega⟩
        have x := points a
        have y := points b
        unfold Row.approach at x y
        rw [← adjacent] at y
        exact (agreement t (dirs a) (dirs b) sep x y).symm.trans (ih a.isLt)
    intro i
    exact same i.val i.isLt
  · exact ⟨false,fun i => (positive (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)).elim⟩

theorem exact_row {V : Type} {arc : V → V → Prop} {n : Nat} (row : Row V n) (t : Tour arc)
    (spec : row.spec t) (noBypass : ∀ i,omittedBypass arc (row.positive i) (row.leftPort i) (row.rightPort i)) :
    ∃ dir : Bool,∀ i,row.approach t dir i ∧ row.middle t dir (dir == row.positive i) i := by
  have point (i : Fin n) := exact_local t (row.positive i) (spec i).1 (spec i).2.1 (spec i).2.2 (noBypass i)
  let dirs : Fin n → Bool := fun i => Classical.choose (point i)
  have chosen (i : Fin n) : row.approach t (dirs i) i ∧ row.middle t (dirs i) (dirs i == row.positive i) i :=
    Classical.choose_spec (point i)
  obtain ⟨d,hd⟩ := direction_constant row t dirs (fun i => (chosen i).1)
  exact ⟨d,fun i => hd i ▸ chosen i⟩

theorem optional_row {V : Type} {arc : V → V → Prop} {n : Nat} (row : Row V n) (t : Tour arc)
    (spec : row.spec t) :
    ∃ (dir : Bool) (detour : Fin n → Bool),∀ i,row.approach t dir i ∧ row.middle t dir (detour i) i ∧
      (detour i=true → dir=row.positive i) := by
  have point (i : Fin n) := optional_local t (row.positive i) (spec i).1 (spec i).2.1 (spec i).2.2
  let dirs : Fin n → Bool := fun i => Classical.choose (point i)
  let detour : Fin n → Bool := fun i => Classical.choose (Classical.choose_spec (point i))
  have chosen (i : Fin n) : row.approach t (dirs i) i ∧ row.middle t (dirs i) (detour i) i ∧
      (detour i=true → dirs i=row.positive i) := Classical.choose_spec (Classical.choose_spec (point i))
  obtain ⟨d,hd⟩ := direction_constant row t dirs (fun i => (chosen i).1)
  exact ⟨d,detour,fun i => hd i ▸ chosen i⟩

/-- Every visit to a clause has a predecessor that is a detour entry, and
distinct entries cannot precede the same visit. -/
theorem clause_once {V : Type} {arc : V → V → Prop} {k : Nat} (t : Tour arc) (c : V)
    (entry : Fin k → V) (selected : Fin k → Bool)
    (distinct : ∀ i j,entry i=entry j → i=j)
    (covered : ∀ v,arc v c → ∃ i,entry i=v)
    (detours : ∀ i,t.nextOf (entry i)=c ↔ selected i=true) : PermutationMatrix.ExactlyOne selected := by
  obtain ⟨i,atEntry⟩ := covered (t.prevOf c) (t.incoming c)
  have hits (j : Fin k) (picked : selected j=true) : entry j=t.prevOf c :=
    ((t.prev_iff_next (entry j) c).mpr ((detours j).mpr picked)).symm
  refine ⟨⟨i,(detours i).mp ((t.prev_iff_next (entry i) c).mp atEntry.symm)⟩,?_⟩
  intro j l a b
  exact distinct _ _ ((hits j a).trans (hits l b).symm)

end NPFormal.PortChain
