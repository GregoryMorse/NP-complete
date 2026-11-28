import NPFormal.CSP.OneHotTables
import NPFormal.RetainedCores
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OneHotProduct
open PermutationMatrix OneHotTables

structure Placement (n r c : Nat) where
  address : Fin n → Fin r × Fin c
  injective : Function.Injective address

structure State (n r c : Nat) where
  input : Fin n → Bool
  rows : Fin r → Bool
  cols : Fin c → Bool

def Valid {n r c : Nat} (p : Placement n r c) (s : State n r c) : Prop :=
  ExactlyOne s.rows ∧ ExactlyOne s.cols ∧
  (∀ i, s.input i=true ↔ s.rows (p.address i).1=true ∧ s.cols (p.address i).2=true) ∧
  (∀ a b, s.rows a=true → s.cols b=true → ∃ i,p.address i=(a,b))

def select {n r c : Nat} (p : Placement n r c) (i : Fin n) : State n r c :=
  ⟨label i,label (p.address i).1,label (p.address i).2⟩

theorem select_valid {n r c : Nat} (p : Placement n r c) (i : Fin n) : Valid p (select p i) := by
  refine ⟨label_one _,label_one _,?_,?_⟩
  · intro j
    change (j==i)=true ↔ ((p.address j).1==(p.address i).1)=true ∧ ((p.address j).2==(p.address i).2)=true
    simp only [beq_iff_eq]
    exact ⟨fun eq => by subst j; exact ⟨rfl,rfl⟩,fun both => p.injective (Prod.ext both.1 both.2)⟩
  · intro a b ra cb
    exact ⟨i,Prod.ext (eq_of_beq ra).symm (eq_of_beq cb).symm⟩

theorem determined {n r c : Nat} (p : Placement n r c) (s : State n r c) (good : Valid p s) :
    ∃ i,s=select p i := by
  let a := selected s.rows good.1
  let b := selected s.cols good.2.1
  obtain ⟨i,place⟩ := good.2.2.2 a b (selected_true _ good.1) (selected_true _ good.2.1)
  have rows : s.rows=label (p.address i).1 := by
    have eq := congrArg Prod.fst place
    rw [eq]
    funext j
    apply Bool.eq_iff_iff.mpr
    exact (bit_iff s.rows good.1 j).trans beq_iff_eq.symm
  have cols : s.cols=label (p.address i).2 := by
    have eq := congrArg Prod.snd place
    rw [eq]
    funext j
    apply Bool.eq_iff_iff.mpr
    exact (bit_iff s.cols good.2.1 j).trans beq_iff_eq.symm
  have inp : s.input=label i := by
    funext j
    apply Bool.eq_iff_iff.mpr
    have iffGood := good.2.2.1 j
    rw [rows,cols] at iffGood
    exact iffGood.trans ((select_valid p i).2.2.1 j).symm
  exact ⟨i,by cases s; simp_all [select]⟩

theorem valid_input {n r c : Nat} (p : Placement n r c) (s : State n r c) (good : Valid p s) :
    ExactlyOne s.input := by
  obtain ⟨i,shape⟩ := determined p s good
  rw [shape]
  exact label_one i

/-- The inverse returns only the retained input bits. -/
def codec {n r c : Nat} (p : Placement n r c) :
    WitnessEquiv {x : Fin n → Bool // ExactlyOne x} {s : State n r c // Valid p s} where
  encode w := ⟨select p (selected w.val w.property),select_valid p _⟩
  decode s := ⟨s.val.input,valid_input p s.val s.property⟩
  decode_encode w := by
    apply Subtype.ext
    funext j
    apply Bool.eq_iff_iff.mpr
    exact beq_iff_eq.trans (bit_iff w.val w.property j).symm
  encode_decode s := by
    apply Subtype.ext
    obtain ⟨i,shape⟩ := determined p s.val s.property
    have which := (bit_iff s.val.input (valid_input p s.val s.property) i).mp (by
      rw [shape]
      simp [select,label])
    change select p (selected s.val.input (valid_input p s.val s.property))=s.val
    rw [← which]
    exact shape.symm

/-- The existing all-arity lower bounds on zero/singleton probes apply to
    every projected exactly-one block, including uniform positive factors. -/
theorem zero_hot {n : Nat} {H : Type} (f : GadgetSubstitution.Formula (Sum (Fin n) H))
    (contract : ∀ w : Fin n → Bool,
      ExactlyOne w ↔ ∃ h : H → Bool,GadgetSubstitution.evaluate .cnf f (Sum.elim w h)=true) :
    RetainedCores.ZeroHot f := by
  constructor
  · intro h
    apply Bool.eq_false_iff.mpr
    intro good
    have yes := (contract (fun _ => false)).mpr ⟨h,good⟩
    obtain ⟨i,found⟩ := yes.1
    contradiction
  · intro i
    exact (contract (label i)).mp (label_one i)

end NPFormal.OneHotProduct
