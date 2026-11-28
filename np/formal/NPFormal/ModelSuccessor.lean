import NPFormal.Composition
import NPFormal.BooleanGadgets
import NPFormal.GadgetSubstitution
set_option linter.unusedSimpArgs false
namespace NPFormal

/-- Complete enumeration of a disjoint union; counts add, including empties. -/
def Enumeration.sum {A B : Type} (ea : Enumeration A) (eb : Enumeration B) : Enumeration (A ⊕ B) where
  values := ea.values.map Sum.inl ++ eb.values.map Sum.inr
  nodup := by
    apply List.pairwise_append.mpr
    refine ⟨ea.nodup.map _ ?_,eb.nodup.map _ ?_,?_⟩
    · intro a b h eq; exact h (Sum.inl.inj eq)
    · intro a b h eq; exact h (Sum.inr.inj eq)
    · intro x hx y hy eq
      obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩:=List.mem_map.mp hy
      cases eq
  complete w := by
    cases w with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a,ea.complete a,rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b,eb.complete b,rfl⟩)

theorem Enumeration.sum_length {A B : Type} (ea : Enumeration A) (eb : Enumeration B) :
    (ea.sum eb).values.length=ea.values.length+eb.values.length := by simp [Enumeration.sum]

namespace ModelSuccessor

abbrev Valid {A : Type} (F pins : A → Prop) (w : A × Bool × Bool) : Prop :=
  F w.1 ∧ (w.2.2=true → pins w.1 ∧ w.2.1=false)

/-- Only a certified isolating pin set is needed to add the singleton branch. -/
def equivalence {A : Type} (F pins : A → Prop) (corner : A) (validCorner : F corner)
    (pinnedCorner : pins corner) (unique : ∀ a, F a → pins a → a=corner) :
    WitnessEquiv {w // Valid F pins w} (({a // F a} × Bool) ⊕ Unit) where
  encode w := if w.val.2.2 then .inr () else .inl (⟨w.val.1,w.property.1⟩,w.val.2.1)
  decode w := match w with
    | .inl p => ⟨(p.1.val,p.2,false),p.1.property,by simp⟩
    | .inr _ => ⟨(corner,false,true),validCorner,fun _ => ⟨pinnedCorner,rfl⟩⟩
  decode_encode w := by
    rcases w with ⟨⟨a,b,c⟩,ha,hg⟩
    cases c with
    | false => rfl
    | true =>
      have forced:=hg rfl
      have fixed:=unique a ha forced.1
      have free:=forced.2
      change b=false at free
      subst a; subst b; rfl
  encode_decode w := by
    cases w with
    | inl p => rfl
    | inr u => cases u; rfl

/-- Count multiplication/addition follows from the explicit witness bijection. -/
theorem count {A : Type} (F pins : A → Prop) (corner : A) (validCorner : F corner)
    (pinnedCorner : pins corner) (unique : ∀ a, F a → pins a → a=corner)
    (source : Enumeration {a // F a}) (target : Enumeration {w // Valid F pins w}) :
    target.values.length=2*source.values.length+1 := by
  classical
  let Q:=({a // F a} × Bool) ⊕ Unit
  letI : BEq Q := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq Q := {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  let singleton : Enumeration Unit := ⟨[()],by simp,fun u => by cases u; simp⟩
  have eq:=witness_count_eq (equivalence F pins corner validCorner pinnedCorner unique) target
    ((source.product BooleanGadgets.boolEnumeration).sum singleton)
  simpa [Enumeration.sum_length,Enumeration.product_length,BooleanGadgets.boolEnumeration,singleton,Nat.mul_comm] using eq

open GadgetSubstitution

def embed {V : Type} (v : V) : Signed (V ⊕ Bool) := ⟨.inl v,true⟩
def assignment {V : Type} (a : V → Bool) (b c : Bool) : V ⊕ Bool → Bool :=
  Sum.elim a (fun v => if v then c else b)

def rows {V : Type} (formula : Formula V) (pins : List (Signed V)) : Formula (V ⊕ Bool) :=
  substitute embed formula ++ pins.map (fun lit => [⟨.inr true,false⟩,substLiteral embed lit]) ++
    [[⟨.inr true,false⟩,⟨.inr false,false⟩]]

theorem evaluate_append {V : Type} (left right : Formula V) (a : V → Bool) :
    evaluate .cnf (left++right) a = (evaluate .cnf left a && evaluate .cnf right a) := by
  simp [evaluate,List.all_append]

/-- The actual emitted CNF realizes the selector relation in the generic bijection. -/
theorem rows_semantics {V : Type} (formula : Formula V) (pins : List (Signed V))
    (a : V → Bool) (b c : Bool) :
    evaluate .cnf (rows formula pins) (assignment a b c)=
      (evaluate .cnf formula a && (!c || (pins.all (fun lit => lit.eval a) && !b))) := by
  simp only [rows,evaluate_append,evaluate_substitute]
  have old : pullback embed (assignment a b c)=a := by funext v; rfl
  rw [old]
  have atom (lit : Signed V) : (substLiteral embed lit).eval (assignment a b c)=lit.eval a := by
    rw [eval_substLiteral,old]
  have selector : (Signed.mk (Sum.inr true) false).eval (assignment a b c)=!c := rfl
  have free : (Signed.mk (Sum.inr false) false).eval (assignment a b c)=!b := rfl
  simp only [evaluate,List.all_map,List.map_map,Function.comp_def,rowTruth,List.any_cons,
    List.any_nil,atom,selector,free,Bool.or_false,List.all_cons,List.all_nil,Bool.and_true]
  cases c <;> simp [selector,free,atom,Bool.and_assoc]

theorem rows_width_bound {V : Type} (formula : Formula V) (pins : List (Signed V)) (k : Nat)
    (two : 2≤ k) (width : ∀ row ∈ formula, row.length≤ k) : ∀ row ∈ rows formula pins, row.length≤ k := by
  intro row hr
  simp only [rows,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (h | ⟨lit,_,rfl⟩) | rfl
  · exact substitution_width embed formula k width row h
  · simpa using two
  · simpa using two

theorem rows_width {V : Type} (formula : Formula V) (pins : List (Signed V))
    (width : ∀ row ∈ formula, row.length≤ 3) : ∀ row ∈ rows formula pins, row.length≤ 3 :=
  rows_width_bound formula pins 3 (by decide) width

theorem rows_binary {V : Type} (formula : Formula V) (pins : List (Signed V))
    (width : ∀ row ∈ formula, row.length≤ 2) : ∀ row ∈ rows formula pins, row.length≤ 2 :=
  rows_width_bound formula pins 2 (by decide) width

theorem rows_parameters {V : Type} (formula : Formula V) (pins : List (Signed V)) :
    (rows formula pins).length=formula.length+pins.length+1 ∧
    ((rows formula pins).map List.length).sum=(formula.map List.length).sum+2*pins.length+2 := by
  have costs : ((pins.map (fun lit => [Signed.mk (Sum.inr true) false,substLiteral embed lit])).map List.length).sum=2*pins.length := by
    induction pins with
    | nil => rfl
    | cons lit pins ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.length_nil,Nat.mul_succ,ih]
      omega
  have sizes:=substitution_sizes (@embed V) formula
  simp only [rows,List.length_append,List.length_map,List.length_cons,List.length_nil,List.map_append,
    List.sum_append,List.map_cons,List.sum_cons,List.sum_nil,sizes.1,sizes.2,costs]
  simp

/-- No target assignments are omitted by the pair/selector representation. -/
def assignmentEquiv {V : Type} : WitnessEquiv ((V → Bool) × Bool × Bool) ((V ⊕ Bool) → Bool) where
  encode w := assignment w.1 w.2.1 w.2.2
  decode a := (fun v => a (.inl v),a (.inr false),a (.inr true))
  decode_encode _ := rfl
  encode_decode a := by funext v; cases v with
    | inl i => rfl
    | inr b => cases b <;> rfl

/-- The concrete CNF has exactly the ordinary pair branch and one corner. -/
def cnfEquivalence {V : Type} (formula : Formula V) (pins : List (Signed V)) (corner : V → Bool)
    (validCorner : evaluate .cnf formula corner=true)
    (pinnedCorner : pins.all (fun lit => lit.eval corner)=true)
    (unique : ∀ a, evaluate .cnf formula a=true → pins.all (fun lit => lit.eval a)=true → a=corner) :
    WitnessEquiv {a // evaluate .cnf (rows formula pins) a=true}
      (({a // evaluate .cnf formula a=true} × Bool) ⊕ Unit) :=
  ((@assignmentEquiv V).restrict
    (Valid (fun a => evaluate .cnf formula a=true) (fun a => pins.all (fun lit => lit.eval a)=true))
    (fun a => evaluate .cnf (rows formula pins) a=true) (fun w => by
      change Valid _ _ w ↔ evaluate .cnf (rows formula pins) (assignment w.1 w.2.1 w.2.2)=true
      rw [rows_semantics]
      cases h : w.2.2 <;> simp [Valid,h])).symm.trans
    (equivalence _ _ corner validCorner pinnedCorner unique)

end ModelSuccessor
end NPFormal
