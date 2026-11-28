import NPFormal.PrivateLayout
import NPFormal.ClauseCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

/-! Retained coordinates followed by fresh private intervals in source order.
The construction is independent of the semantics or width of a local block. -/
namespace NPFormal.ForwardBlocks
open GadgetSubstitution

structure Block (n : Nat) where
  helpers : Nat
  rows : Formula (Sum (Fin n) (Fin helpers))

def Fibre {n : Nat} (b : Block n) (a : Fin n → Bool) :=
  {w : Fin b.helpers → Bool // evaluate .cnf b.rows (Sum.elim a w)=true}

def leftVar {n : Nat} (p q : Nat) : Sum (Fin n) (Fin p) → Signed (Sum (Fin n) (Fin (p+q))) :=
  Sum.elim (fun i => ⟨.inl i,true⟩) (fun i => ⟨.inr (i.castAdd q),true⟩)

def rightVar {n : Nat} (p q : Nat) : Sum (Fin n) (Fin q) → Signed (Sum (Fin n) (Fin (p+q))) :=
  Sum.elim (fun i => ⟨.inl i,true⟩) (fun i => ⟨.inr (i.natAdd p),true⟩)

def append {n : Nat} (left right : Block n) : Block n :=
  ⟨left.helpers+right.helpers,substitute (leftVar _ _) left.rows ++ substitute (rightVar _ _) right.rows⟩

def empty (n : Nat) : Block n := ⟨0,[]⟩

def concat {n : Nat} : List (Block n) → Block n
  | [] => empty n
  | left::rest => append left (concat rest)

private theorem lift_left {n p q : Nat} (a : Fin n → Bool) (x : Fin p → Bool) (y : Fin q → Bool) :
    pullback (leftVar p q) (Sum.elim a (Fin.addCases x y)) = Sum.elim a x := by
  funext v
  cases v <;> simp [pullback,leftVar,Signed.eval]

private theorem lift_right {n p q : Nat} (a : Fin n → Bool) (x : Fin p → Bool) (y : Fin q → Bool) :
    pullback (rightVar p q) (Sum.elim a (Fin.addCases x y)) = Sum.elim a y := by
  funext v
  cases v <;> simp [pullback,rightVar,Signed.eval]

private def productSubtype {A B : Type} (P : A → Prop) (Q : B → Prop) :
    WitnessEquiv ({a // P a} × {b // Q b}) {w : A × B // P w.1 ∧ Q w.2} where
  encode w := ⟨(w.1.val,w.2.val),w.1.property,w.2.property⟩
  decode w := (⟨w.val.1,w.property.1⟩,⟨w.val.2,w.property.2⟩)
  decode_encode _ := rfl
  encode_decode _ := rfl

def appendFibre {n : Nat} (a : Fin n → Bool) (left right : Block n) :
    WitnessEquiv (Fibre left a × Fibre right a) (Fibre (append left right) a) :=
  (productSubtype _ _).trans ((PrivateLayout.join left.helpers right.helpers Bool).restrict _ _ (fun w => by
    change (_ ∧ _) ↔ evaluate .cnf (append left right).rows (Sum.elim a (Fin.addCases w.1 w.2))=true
    simp only [append,evaluate,List.all_append,Bool.and_eq_true]
    change (_ ∧ _) ↔ evaluate .cnf (substitute (leftVar _ _) left.rows) (Sum.elim a (Fin.addCases w.1 w.2))=true ∧
      evaluate .cnf (substitute (rightVar _ _) right.rows) (Sum.elim a (Fin.addCases w.1 w.2))=true
    rw [evaluate_substitute,evaluate_substitute,lift_left,lift_right]
    rfl))

def emptyFibre {n : Nat} (a : Fin n → Bool) : WitnessEquiv Unit (Fibre (empty n) a) where
  encode _ := ⟨Fin.elim0,rfl⟩
  decode _ := ()
  decode_encode u := by cases u; rfl
  encode_decode w := by apply Subtype.ext; funext i; exact Fin.elim0 i

theorem project {n : Nat} (a : Fin n → Bool) (bs : List (Block n)) (w : Fibre (concat bs) a) :
    ∀ b∈bs,Nonempty (Fibre b a) := by
  induction bs with
  | nil => simp
  | cons left tail ih =>
    let split := (appendFibre a left (concat tail)).decode w
    intro b member
    rcases List.mem_cons.mp member with rfl|later
    · exact ⟨split.1⟩
    · exact ih split.2 b later

def pack {n : Nat} {T : Type} (a : Fin n → Bool) (bs : List T) (build : T → Block n)
    (localModels : ∀ b∈bs,Fibre (build b) a) : Fibre (concat (bs.map build)) a :=
  match bs with
  | [] => (emptyFibre a).encode ()
  | left::tail => (appendFibre a (build left) (concat (tail.map build))).encode
      (localModels left List.mem_cons_self,pack a tail build (fun b h => localModels b (List.mem_cons_of_mem _ h)))

def witnesses {n : Nat} {T : Type} (a : Fin n → Bool) (bs : List T) (build : T → Block n)
    (unique : ∀ b∈bs,WitnessEquiv Unit (Fibre (build b) a)) : WitnessEquiv Unit (Fibre (concat (bs.map build)) a) :=
  match bs with
  | [] => emptyFibre a
  | left::tail =>
    let unitPair : WitnessEquiv Unit (Unit × Unit) := ⟨fun _ => ((),()),fun _ => (),
      fun w => by cases w; rfl,fun w => by rcases w with ⟨⟨⟩,⟨⟩⟩; rfl⟩
    (unitPair.trans ((unique left List.mem_cons_self).product
      (witnesses a tail build (fun b found => unique b (List.mem_cons_of_mem _ found))))).trans
      (appendFibre a (build left) (concat (tail.map build)))

theorem parameters {n : Nat} (bs : List (Block n)) :
    (concat bs).helpers=(bs.map Block.helpers).sum ∧
      (concat bs).rows.length=(bs.map (fun b => b.rows.length)).sum ∧
      ClauseCosts.cost id (concat bs).rows=(bs.map (fun b => ClauseCosts.cost id b.rows)).sum := by
  induction bs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons left tail ih =>
    simp only [concat,append,List.map_cons,List.sum_cons,List.length_append,substitution_sizes,
      ClauseCosts.append,ClauseCosts.substitute,ih.1,ih.2.1,ih.2.2,and_self]

theorem width {n : Nat} (bs : List (Block n)) (k : Nat) (bound : ∀ b∈bs,ClauseCosts.width b.rows≤k) :
    ClauseCosts.width (concat bs).rows≤k := by
  induction bs with
  | nil => exact Nat.zero_le _
  | cons left tail ih =>
    simp only [concat,append,ClauseCosts.width_append,ClauseCosts.width_substitute,Nat.max_le]
    exact ⟨bound left List.mem_cons_self,ih (fun b h => bound b (List.mem_cons_of_mem _ h))⟩

end NPFormal.ForwardBlocks
