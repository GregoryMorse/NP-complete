import NPFormal.MonotoneFibers
import NPFormal.RetainedCores
import NPFormal.WidthObstruction
set_option linter.unusedSimpArgs false
namespace NPFormal.UniformPorts
open GadgetSubstitution

def Nonnegative {n : Nat} {H : Type} (rows : Formula (Sum (Fin n) H)) : Prop :=
  ∀ row ∈ rows, ∀ lit ∈ row, ∀ i : Fin n, lit.var=Sum.inl i → lit.positive=true

theorem monotone {n : Nat} {H : Type} (rows : Formula (Sum (Fin n) H)) (nonnegative : Nonnegative rows)
    (a b : Fin n → Bool) (increasing : ∀ i, a i=true → b i=true) (y : H → Bool)
    (accepted : evaluate .cnf rows (Sum.elim a y)=true) :
    evaluate .cnf rows (Sum.elim b y)=true := by
  apply List.all_eq_true.mpr
  intro row hr
  obtain ⟨v,hv,ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp accepted row hr)
  obtain ⟨lit,hl,he⟩ := List.mem_map.mp hv
  have old : lit.eval (Sum.elim a y)=true := by simpa [←he] using ht
  apply List.any_eq_true.mpr
  refine ⟨lit.eval (Sum.elim b y),List.mem_map.mpr ⟨lit,hl,rfl⟩,?_⟩
  cases var : lit.var with
  | inl i =>
    have sign := nonnegative row hr lit hl i var
    have ha : a i=true := by simpa [Signed.eval,var,sign] using old
    simpa [Signed.eval,var,sign] using increasing i ha
  | inr i => simpa [Signed.eval,var] using old

/-- Reuse the width obstruction after a signed phase change on helpers.
    Boundary ports keep their original meaning and the fixed helper vector
    need not be the all-false vector. -/
theorem narrow_at_helpers {n : Nat} {H : Type} (rows : Formula (Sum (Fin n) H))
    (k : Nat) (narrow : k<n) (width : ∀ row ∈ rows, row.length≤k) (y : H → Bool)
    (zero : evaluate .cnf rows (Sum.elim (fun _ => false) y)=false)
    (hots : ∀ j : Fin n, evaluate .cnf rows (Sum.elim (fun i => i==j) y)=true) : False := by
  let rename : Sum (Fin n) H → Signed (Sum (Fin n) H) := fun v =>
    match v with | .inl i => ⟨.inl i,true⟩ | .inr i => ⟨.inr i,!y i⟩
  have pullZero : pullback rename (fun _ => false)=Sum.elim (fun _ => false) y := by
    funext v
    cases v with
    | inl i => rfl
    | inr i => cases hy : y i <;> simp [pullback,rename,Signed.eval,hy]
  have pullHot (j : Fin n) : pullback rename (WidthObstruction.hot j)=Sum.elim (fun i => i==j) y := by
    funext v
    cases v with
    | inl i => rfl
    | inr i => cases hy : y i <;> simp [pullback,rename,Signed.eval,hy,WidthObstruction.hot]
  apply WidthObstruction.narrow_impossible (substitute rename rows) k narrow (substitution_width rename rows k width)
  · rw [evaluate_substitute,pullZero]
    exact zero
  · intro j
    rw [evaluate_substitute,pullHot]
    exact hots j

/-- A narrow retained OR interface with positive equal one-hot/top fibers
    needs a negative boundary literal. Helpers may have arbitrary signs. -/
theorem no_uniform {n h k q : Nat} (rows : Formula (Sum (Fin n) (Fin h)))
    (narrow : k<n) (width : ∀ row ∈ rows, row.length≤k)
    (positive : 0<q) (nonnegative : Nonnegative rows)
    (zero : ∀ y, evaluate .cnf rows (Sum.elim (fun _ => false) y)=false)
    (top : ((CanonicalColumns.columns h).values.filter
      (fun y => evaluate .cnf rows (Sum.elim (fun _ => true) y))).length=q)
    (hots : ∀ j : Fin n, ((CanonicalColumns.columns h).values.filter
      (fun y => evaluate .cnf rows (Sum.elim (fun i => i==j) y))).length=q) : False := by
  let relation := fun (x : Fin n → Bool) (y : Fin h → Bool) => evaluate .cnf rows (Sum.elim x y)
  obtain ⟨y,_,_,all⟩ := MonotoneFibers.shared_world (CanonicalColumns.columns h).values relation
    (fun _ => true) (fun j : Fin n => fun i => i==j) (by simpa [relation,top] using positive)
    (fun j y _ accepted => monotone rows nonnegative _ _ (fun _ _ => rfl) y accepted)
    (fun j => (hots j).trans top.symm)
  exact narrow_at_helpers rows k narrow width y (zero y) all

theorem core_nonnegative {n : Nat} {H : Type} (rows : Formula (Sum (Fin n) H))
    (minimal : MinimalCores.Minimal RetainedCores.zeroHolds rows) : Nonnegative rows := by
  intro row hr lit hl i var
  exact RetainedCores.no_negative_port rows minimal row hr lit hl i var

end NPFormal.UniformPorts
