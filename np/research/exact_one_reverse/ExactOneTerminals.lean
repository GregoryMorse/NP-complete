import NPFormal.MinimalCores

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactOneTerminals
open GadgetSubstitution MinimalCores

abbrev Label (n : Nat) (H : Type) := Sum (Fin n) H
abbrev Input (n : Nat) := Fin n → Bool

def holds {n : Nat} {H : Type} (x : Input n) (row : List (Signed (Label n H))) (h : H → Bool) : Bool :=
  rowTruth .exactOne (row.map (fun l => l.eval (Sum.elim x h)))

def realizes {n : Nat} {H : Type} (rows : Formula (Label n H)) : Prop :=
  ∀ x : Input n, (∃ i, x i = true) ↔ Sat (holds x) rows

private theorem pair_in_row {A : Type} (p q : A) (different : p ≠ q) (row : List A)
    (hp : p ∈ row) (hq : q ∈ row) : [p,q].Sublist row ∨ [q,p].Sublist row := by
  induction row with
  | nil => simp at hp
  | cons a rest ih =>
    rcases List.mem_cons.mp hp with rfl | inRest
    · have hq' : q ∈ rest := (List.mem_cons.mp hq).resolve_left different.symm
      exact Or.inl (List.Sublist.cons_cons _ (List.singleton_sublist.mpr hq'))
    · rcases List.mem_cons.mp hq with rfl | other
      · exact Or.inr (List.Sublist.cons_cons _ (List.singleton_sublist.mpr inRest))
      · exact (ih inRest other).imp (List.Sublist.cons _) (List.Sublist.cons _)

private theorem remaining_port {n : Nat} (wide : 3 ≤ n) (i j : Fin n) :
    ∃ s : Fin n, s ≠ i ∧ s ≠ j := by
  apply Classical.byContradiction
  intro none
  have cover : List.finRange n ⊆ [i,j] := by
    intro s _
    by_cases ei : s = i
    · simp [ei]
    by_cases ej : s = j
    · simp [ej]
    exact False.elim (none ⟨s,ei,ej⟩)
  have short := (List.nodup_finRange n).length_le_of_subset cover
  simp at short
  omega

theorem row_has_at_most_one_input {n : Nat} {H : Type} (wide : 3 ≤ n)
    (rows : Formula (Label n H)) (good : realizes rows) (row : List (Signed (Label n H)))
    (member : row ∈ rows) (i j : Fin n)
    (hi : Sum.inl i ∈ row.map Signed.var) (hj : Sum.inl j ∈ row.map Signed.var) : i = j := by
  by_cases same : i = j
  · exact same
  exfalso
  obtain ⟨a,ma,va⟩ := List.mem_map.mp hi
  obtain ⟨b,mb,vb⟩ := List.mem_map.mp hj
  obtain ⟨s,si,sj⟩ := remaining_port wide i j
  let x : Input n := fun u => if u = i then a.positive else if u = j then b.positive else true
  obtain ⟨privates,hw⟩ := (good x).mp ⟨s,by simp [x,si,sj]⟩
  let lit := fun l : Signed (Label n H) => l.eval (Sum.elim x privates)
  have ha : lit a = true := by cases sign : a.positive <;> simp [lit,Signed.eval,va,x,sign]
  have hb : lit b = true := by cases sign : b.positive <;> simp [lit,Signed.eval,vb,x,sign,Ne.symm same]
  have distinct : a ≠ b := by intro eq; apply same; simpa [eq,vb] using va.symm
  have sub : [true,true].Sublist (row.map lit) := by
    rcases pair_in_row a b distinct row ma mb with p | p <;> simpa [ha,hb] using p.map lit
  have capacity := sub.count_le true
  have accepted : (row.map lit).count true = 1 :=
    of_decide_eq_true (List.all_eq_true.mp hw row member)
  simp [accepted] at capacity

private theorem input_appears {n : Nat} {H : Type} (rows : Formula (Label n H))
    (good : realizes rows) (i : Fin n) :
    ∃ row ∈ rows, Sum.inl i ∈ row.map Signed.var := by
  apply Classical.byContradiction
  intro absent
  let x : Input n := fun j => decide (i = j)
  obtain ⟨privates,hw⟩ := (good x).mp ⟨i,by simp [x]⟩
  have zero : accepts (holds (fun _ => false)) rows privates = true := by
    apply List.all_eq_true.mpr
    intro row hr
    have same : holds (fun _ => false) row privates = holds x row privates := by
      unfold holds
      congr 1
      apply List.map_congr_left
      intro l hl
      have no : l.var ≠ Sum.inl i := fun eq => absent ⟨row,hr,List.mem_map.mpr ⟨l,hl,eq⟩⟩
      cases v : l.var with
      | inr h => simp [Signed.eval,v]
      | inl j =>
        have off : i ≠ j := by intro eq; apply no; simp [v,eq]
        simp [Signed.eval,v,x,off]
    rw [same]
    exact List.all_eq_true.mp hw row hr
  obtain ⟨_,impossible⟩ := (good (fun _ => false)).mpr ⟨privates,zero⟩
  contradiction

/-- Every row can carry at most one retained input, and every input is essential. -/
theorem decision_lower_bound {n : Nat} {H : Type} (wide : 3 ≤ n)
    (rows : Formula (Label n H)) (good : realizes rows) : n ≤ rows.length := by
  classical
  let pick := fun i : Fin n => Classical.choose (input_appears rows good i)
  have info (i : Fin n) : pick i ∈ rows ∧ Sum.inl i ∈ (pick i).map Signed.var :=
    Classical.choose_spec (input_appears rows good i)
  have injective : Function.Injective pick := by
    intro i j eq
    exact row_has_at_most_one_input wide rows good (pick i) (info i).1 i j (info i).2 (eq ▸ (info j).2)
  have nodup : ((List.finRange n).map pick).Nodup :=
    (List.nodup_finRange n).map pick (fun i j ne eq => ne (injective eq))
  have cover : (List.finRange n).map pick ⊆ rows := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact (info i).1
  simpa using nodup.length_le_of_subset cover

def triple (a b c : Bool) : Bool := rowTruth .exactOne [a,b,c]

theorem binary_terminal (x y h : Bool) :
    triple (!x) (!y) h = true ↔ (x || y) = true ∧ h = (x && y) := by
  cases x <;> cases y <;> cases h <;> decide

theorem unit_terminal (x : Bool) : triple x (!x) (!x) = true ↔ x = true := by
  cases x <;> decide

def decision (x y z a b c d : Bool) : Bool :=
  triple x a b && triple (!y) a c && triple (!z) b d

def counted (x y z a b c d e : Bool) : Bool := decision x y z a b c d && triple a d e

def privateA (x z : Bool) : Bool := !x && !z
def privateB (x z : Bool) : Bool := !x && z
def privateC (x y z : Bool) : Bool := y && !(privateA x z)
def privateD (x z : Bool) : Bool := z && !(privateB x z)
def privateE (x z : Bool) : Bool := !(privateA x z || privateD x z)

/-- The fourth row selects a unique completion of every satisfying input. -/
theorem exact_witness (x y z a b c d e : Bool) :
    counted x y z a b c d e = true ↔
    (x || y || z) = true ∧ a = privateA x z ∧ b = privateB x z ∧
      c = privateC x y z ∧ d = privateD x z ∧ e = privateE x z := by
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

def decisionCount (x y z : Bool) : Nat :=
  let bits := [false,true]
  let candidates := bits.flatMap (fun a =>
    bits.flatMap (fun b => bits.flatMap (fun c => bits.map (fun d => (a,b,c,d)))))
  (candidates.filter (fun p => decision x y z p.1 p.2.1 p.2.2.1 p.2.2.2)).length

theorem decision_count (x y z : Bool) : decisionCount x y z =
    if (x || y || z) then (if !x && y && z then 2 else 1) else 0 := by
  cases x <;> cases y <;> cases z <;> decide

/-- The OR4 decision layout has five triples and seven private bits.
    The first row selects a branch when x is false. The second branch
    uses one more exact-one row to choose between z and w. -/
def decision4 (x y z w a b c d e f g : Bool) : Bool :=
  triple x a b && triple (!y) a c && triple (!b) d e && triple (!z) d f && triple (!w) e g

theorem decision4_sound (x y z w a b c d e f g : Bool)
    (accepted : decision4 x y z w a b c d e f g = true) : (x || y || z || w) = true := by
  cases x <;> cases y <;> cases z <;> cases w <;> try rfl
  cases a <;> cases b <;> cases d <;> cases e <;>
    simp [decision4,triple,rowTruth] at accepted

theorem decision4_complete (x y z w : Bool) (source : (x || y || z || w) = true) :
    ∃ a b c d e f g, decision4 x y z w a b c d e f g = true := by
  let a := !x && y
  let b := !x && !y
  let d := b && z
  let e := b && !z
  refine ⟨a,b,y && !a,d,e,z && !d,w && !e,?_⟩
  cases x <;> cases y <;> cases z <;> cases w <;> first | decide | contradiction

end NPFormal.ExactOneTerminals
