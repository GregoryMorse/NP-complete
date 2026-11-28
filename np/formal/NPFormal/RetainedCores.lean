import NPFormal.MinimalCores
import NPFormal.FiniteCores
import NPFormal.UnitElimination
set_option linter.unusedSimpArgs false
namespace NPFormal.RetainedCores
open GadgetSubstitution MinimalCores

def value {n : Nat} {H : Type} (row : List (Signed (Sum (Fin n) H)))
    (x : Fin n → Bool) (y : H → Bool) : Bool :=
  rowTruth .cnf (row.map (fun l => l.eval (Sum.elim x y)))

def zeroHolds {n : Nat} {H : Type} (row : List (Signed (Sum (Fin n) H))) (y : H → Bool) : Bool :=
  value row (fun _ => false) y

def hotHolds {n : Nat} {H : Type} (j : Fin n) (row : List (Signed (Sum (Fin n) H))) (y : H → Bool) : Bool :=
  value row (fun i => i==j) y

/-- The zero and one-hot part of an OR projection interface. It does not
    assume unique extensions or uniform positive multiplicities. -/
def ZeroHot {n : Nat} {H : Type} (rows : Formula (Sum (Fin n) H)) : Prop :=
  Unsat zeroHolds rows ∧ ∀ j : Fin n, Sat (hotHolds j) rows

theorem extract {n : Nat} {H : Type} (rows : Formula (Sum (Fin n) H)) (valid : ZeroHot rows) :
    ∃ core, core.Sublist rows ∧ Minimal zeroHolds core ∧ ZeroHot core := by
  obtain ⟨core,sub,minimal⟩ := MinimalCores.extract zeroHolds rows valid.1
  exact ⟨core,sub,minimal,minimal.1,fun j => sat_sublist (hotHolds j) sub (valid.2 j)⟩

theorem onehot_repair {n : Nat} {H : Type} (row : List (Signed (Sum (Fin n) H)))
    (j : Fin n) (y : H → Bool) (zero : zeroHolds row y=false) (hot : hotHolds j row y=true) :
    ∃ lit ∈ row, lit.var=Sum.inl j ∧ lit.positive=true := by
  obtain ⟨v,hv,ht⟩ := List.any_eq_true.mp hot
  obtain ⟨lit,hl,he⟩ := List.mem_map.mp hv
  have hz : lit.eval (Sum.elim (fun _ => false) y)=false := by
    have h := List.any_eq_false.mp zero _ (List.mem_map.mpr ⟨lit,hl,rfl⟩)
    simpa using h
  have hh : lit.eval (Sum.elim (fun i => i==j) y)=true := by simpa [←he] using ht
  cases lit with
  | mk var sign =>
    cases var with
    | inl i =>
      cases sign with
      | false => simp [Signed.eval] at hz
      | true =>
        have eq : i=j := by simpa [Signed.eval] using hh
        exact ⟨⟨.inl i,true⟩,hl,by simp [eq],rfl⟩
    | inr i =>
      have same : (Signed.eval ⟨Sum.inr i,sign⟩ (Sum.elim (fun _ : Fin n => false) y)) =
          Signed.eval ⟨Sum.inr i,sign⟩ (Sum.elim (fun k : Fin n => k==j) y) := rfl
      rw [same,hh] at hz
      contradiction

/-- Every essential input occurs positively in every zero-unsatisfiable
    subformula that survives all one-hot inputs. -/
theorem ports {n : Nat} {H : Type} (rows : Formula (Sum (Fin n) H)) (valid : ZeroHot rows)
    (j : Fin n) : ∃ row ∈ rows, ∃ lit ∈ row, lit.var=Sum.inl j ∧ lit.positive=true := by
  obtain ⟨y,hy⟩ := valid.2 j
  obtain ⟨row,hr,hz⟩ := List.all_eq_false.mp (valid.1 y)
  obtain ⟨lit,hl,hv,hp⟩ := onehot_repair row j y (by simpa using hz) (List.all_eq_true.mp hy row hr)
  exact ⟨row,hr,lit,hl,hv,hp⟩

theorem no_negative_port {n : Nat} {H : Type} (rows : Formula (Sum (Fin n) H))
    (minimal : Minimal zeroHolds rows) (row : List (Signed (Sum (Fin n) H)))
    (hr : row ∈ rows) (lit : Signed (Sum (Fin n) H)) (hl : lit ∈ row)
    (j : Fin n) (var : lit.var=Sum.inl j) : lit.positive=true := by
  cases sign : lit.positive with
  | true => rfl
  | false =>
    apply False.elim
    apply no_universal_row zeroHolds rows minimal row hr
    intro y
    apply List.any_eq_true.mpr
    refine ⟨lit.eval (Sum.elim (fun _ => false) y),List.mem_map.mpr ⟨lit,hl,rfl⟩,?_⟩
    simp [Signed.eval,sign,var]

def uses {n : Nat} {H : Type} [DecidableEq H] (row : List (Signed (Sum (Fin n) H))) (v : H) : Bool :=
  row.any (fun lit => decide (lit.var=Sum.inr v))

theorem private_pure_extension {n : Nat} {H : Type} [DecidableEq H]
    (rows : Formula (Sum (Fin n) H)) (v : H) (b : Bool)
    (pure : ∀ row ∈ rows, ∀ lit ∈ row, lit.var=Sum.inr v → lit.positive=b)
    (sat : Sat zeroHolds (rows.filter (fun row => !uses row v))) : Sat zeroHolds rows := by
  apply autarky_extension zeroHolds rows (fun row => !uses row v)
    (fun y => UnitElimination.overwrite y v b) ?_ ?_ sat
  · intro row hr removed y
    have present : uses row v=true := by simpa using removed
    obtain ⟨lit,hl,hv⟩ := List.any_eq_true.mp present
    have var : lit.var=Sum.inr v := of_decide_eq_true hv
    have sign := pure row hr lit hl var
    apply List.any_eq_true.mpr
    refine ⟨lit.eval (Sum.elim (fun _ => false) (UnitElimination.overwrite y v b)),List.mem_map.mpr ⟨lit,hl,rfl⟩,?_⟩
    cases b <;> simp [Signed.eval,var,sign]
  · intro row hr retained y hy
    have absent : uses row v=false := by simpa using retained
    have same : value row (fun _ => false) (UnitElimination.overwrite y v b) = value row (fun _ => false) y := by
      apply congrArg (rowTruth .cnf)
      apply List.map_congr_left
      intro lit hl
      have no : lit.var≠Sum.inr v := by
        have h := List.any_eq_false.mp absent lit hl
        simpa using h
      have eq : Sum.elim (fun _ : Fin n => false) (UnitElimination.overwrite y v b) lit.var =
          Sum.elim (fun _ : Fin n => false) y lit.var := by
        cases var : lit.var with
        | inl i => rfl
        | inr i =>
          have ne : i≠v := by intro h; exact no (by simp [var,h])
          simp [UnitElimination.overwrite,ne]
      simp [Signed.eval,eq]
    exact same.trans hy

/-- A helper in a minimal zero-core cannot be pure, regardless of the
    number of declared or unused helper coordinates. -/
theorem private_opposite {n : Nat} {H : Type} [DecidableEq H]
    (rows : Formula (Sum (Fin n) H)) (minimal : Minimal zeroHolds rows)
    (row : List (Signed (Sum (Fin n) H))) (hr : row ∈ rows)
    (lit : Signed (Sum (Fin n) H)) (hl : lit ∈ row) (v : H) (var : lit.var=Sum.inr v) :
    ∃ other ∈ rows, ∃ l ∈ other, l.var=Sum.inr v ∧ l.positive= !lit.positive := by
  classical
  apply Classical.byContradiction
  intro no
  have pure : ∀ other ∈ rows, ∀ l ∈ other, l.var=Sum.inr v → l.positive=lit.positive := by
    intro other ho l hm hv
    by_cases same : l.positive=lit.positive
    · exact same
    · have opposite : l.positive= !lit.positive := by
        cases a : l.positive <;> cases b : lit.positive <;> simp_all
      exact False.elim (no ⟨other,ho,l,hm,hv,opposite⟩)
  have use : uses row v=true := List.any_eq_true.mpr ⟨lit,hl,by simp [var]⟩
  have short := filter_short (fun r => !uses r v) rows ⟨row,hr,by simp [use]⟩
  have sat := minimal.2 (rows.filter (fun r => !uses r v)) List.filter_sublist short
  exact (unsat_iff_not_sat zeroHolds rows).mp minimal.1 (private_pure_extension rows v lit.positive pure sat)

def active {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h))) (v : Fin h) : Bool :=
  rows.any (fun row => uses row v)

def helperCount {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h))) : Nat :=
  ((List.finRange h).filter (active rows)).length

/-- All essential positive ports and both signs of each active helper must
    occupy distinct literal slots. No clause normalization is assumed. -/
theorem literal_budget {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h)))
    (minimal : Minimal zeroHolds rows) (valid : ZeroHot rows) :
    n+2*helperCount rows ≤ (rows.map List.length).sum := by
  classical
  let helpers := FiniteModels.filterEnumeration (finEnumeration h) (active rows)
  let hpairs := helpers.product BooleanGadgets.boolEnumeration
  let ports : List (Signed (Sum (Fin n) (Fin h))) :=
    (List.finRange n).map (fun j => ⟨Sum.inl j,true⟩)
  let privates : List (Signed (Sum (Fin n) (Fin h))) :=
    hpairs.values.map (fun p => ⟨Sum.inr p.1.val,p.2⟩)
  have pn : ports.Nodup := (List.nodup_finRange n).map _ (by
    intro a b ne eq
    exact ne (Sum.inl.inj (congrArg Signed.var eq)))
  have hn : privates.Nodup := hpairs.nodup.map _ (by
    intro a b ne eq
    apply ne
    apply Prod.ext
    · exact Subtype.ext (Sum.inr.inj (congrArg Signed.var eq))
    · exact congrArg Signed.positive eq)
  have joint : (ports++privates).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨pn,hn,?_⟩
    intro a ha b hb eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
    have impossible := congrArg Signed.var eq
    contradiction
  have members : ∀ lit ∈ ports++privates, lit ∈ rows.flatten := by
    intro lit hl
    rcases List.mem_append.mp hl with port | helper
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp port
      obtain ⟨row,hr,l,hm,var,sign⟩ := RetainedCores.ports rows valid j
      have eq : l=⟨Sum.inl j,true⟩ := by cases l; simp_all
      exact List.mem_flatten.mpr ⟨row,hr,eq ▸ hm⟩
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp helper
      have present := p.1.property
      obtain ⟨row,hr,use⟩ := List.any_eq_true.mp present
      obtain ⟨lit,hl,var⟩ := List.any_eq_true.mp use
      have hv : lit.var=Sum.inr p.1.val := of_decide_eq_true var
      by_cases same : lit.positive=p.2
      · have eq : lit=⟨Sum.inr p.1.val,p.2⟩ := by cases lit; simp_all
        exact List.mem_flatten.mpr ⟨row,hr,eq ▸ hl⟩
      · obtain ⟨other,ho,l,hm,lv,ls⟩ := private_opposite rows minimal row hr lit hl p.1.val hv
        have sign : l.positive=p.2 := by
          cases a : lit.positive <;> cases b : p.2 <;> simp_all
        have eq : l=⟨Sum.inr p.1.val,p.2⟩ := by cases l; simp_all
        exact List.mem_flatten.mpr ⟨other,ho,eq ▸ hm⟩
  have length := joint.length_le_of_subset members
  have helperLength : helpers.values.length=helperCount rows := by
    simp only [helpers,FiniteModels.filterEnumeration_length,finEnumeration,helperCount]
  have flattenLength : rows.flatten.length=(rows.map List.length).sum := List.length_flatten
  simpa only [List.length_append,ports,List.length_map,List.length_finRange,privates,
    hpairs,Enumeration.product_length,helperLength,BooleanGadgets.boolEnumeration,List.length_cons,
    List.length_nil,Nat.add_zero,Nat.mul_comm,flattenLength] using length

theorem width_budget {n h k : Nat} (rows : Formula (Sum (Fin n) (Fin h)))
    (minimal : Minimal zeroHolds rows) (valid : ZeroHot rows)
    (width : ∀ row ∈ rows, row.length≤k) :
    n+2*helperCount rows ≤ k*rows.length := by
  have literals := literal_budget rows minimal valid
  have bound := SupportCompression.literals_le_width rows width
  exact Nat.le_trans literals bound

/-- The three-clause OR4 classification needs at most two active helpers,
    even if the declared helper domain is arbitrarily large. -/
theorem or4_three_core_helpers {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h)))
    (minimal : Minimal zeroHolds rows) (valid : ZeroHot rows)
    (width : ∀ row ∈ rows, row.length≤3) (few : rows.length≤3) : helperCount rows≤2 := by
  have budget := width_budget rows minimal valid width
  omega

theorem no_helpers_independent {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h)))
    (none : helperCount rows=0) (row : List (Signed (Sum (Fin n) (Fin h)))) (hr : row ∈ rows)
    (a b : Fin h → Bool) : zeroHolds row a=zeroHolds row b := by
  have empty : (List.finRange h).filter (active rows)=[] := List.length_eq_zero_iff.mp none
  have unused : ∀ v : Fin h, active rows v=false := by
    intro v
    have no := List.filter_eq_nil_iff.mp empty v (List.mem_finRange _)
    simpa using no
  apply congrArg (rowTruth .cnf)
  apply List.map_congr_left
  intro lit hl
  cases var : lit.var with
  | inl i => simp [Signed.eval,var]
  | inr v =>
    have use : uses row v=true := List.any_eq_true.mpr ⟨lit,hl,by simp [var]⟩
    have present : active rows v=true := List.any_eq_true.mpr ⟨row,hr,use⟩
    rw [unused v] at present
    contradiction

theorem core_helper_positive {n h k : Nat} (rows : Formula (Sum (Fin n) (Fin h)))
    (minimal : Minimal zeroHolds rows) (valid : ZeroHot rows)
    (width : ∀ row ∈ rows, row.length≤k) (narrow : k<n) : 0<helperCount rows := by
  apply Nat.pos_of_ne_zero
  intro none
  obtain ⟨row,hr,hz⟩ := List.all_eq_false.mp (valid.1 (fun _ => false))
  have bad : Unsat zeroHolds [row] := by
    intro y
    have same := no_helpers_independent rows none row hr y (fun _ => false)
    simpa [accepts,same] using hz
  have atMostOne : rows.length≤1 := by
    apply Nat.le_of_not_gt
    intro many
    have sat := minimal.2 [row] (List.singleton_sublist.mpr hr) (by simp; omega)
    exact (unsat_iff_not_sat zeroHolds [row]).mp bad sat
  have budget := width_budget rows minimal valid width
  have small : k*rows.length≤k := by
    simpa using Nat.mul_le_mul_left k atMostOne
  omega

theorem sublist_occurrences {V : Type} {left right : Formula V} (sub : left.Sublist right) :
    (left.map List.length).sum≤(right.map List.length).sum := by
  induction sub with
  | slnil => simp
  | cons a sub ih => simp only [List.map_cons,List.sum_cons]; omega
  | cons_cons a sub ih => simp only [List.map_cons,List.sum_cons]; omega

/-- Decision projection alone forces at least n+2 occurrences below the
    width n interface. Exact and positive-uniform contracts inherit it. -/
theorem decision_occurrences {n h k : Nat} (rows : Formula (Sum (Fin n) (Fin h)))
    (valid : ZeroHot rows) (width : ∀ row ∈ rows, row.length≤k) (narrow : k<n) :
    n+2≤(rows.map List.length).sum := by
  obtain ⟨core,sub,minimal,vc⟩ := extract rows valid
  have wc : ∀ row ∈ core, row.length≤k := fun row hr => width row (sub.subset hr)
  have active := core_helper_positive core minimal vc wc narrow
  have literals := literal_budget core minimal vc
  have le := sublist_occurrences sub
  omega

theorem helperCount_le {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h))) : helperCount rows≤h := by
  have h := List.length_filter_le (active rows) (List.finRange h)
  simpa [helperCount] using h

theorem decision_bounds {n h k : Nat} (rows : Formula (Sum (Fin n) (Fin h)))
    (valid : ZeroHot rows) (width : ∀ row ∈ rows, row.length≤k) (narrow : k<n) :
    1≤h ∧ 2≤rows.length ∧ n+2≤(rows.map List.length).sum := by
  obtain ⟨core,sub,minimal,vc⟩ := extract rows valid
  have wc : ∀ row ∈ core, row.length≤k := fun row hr => width row (sub.subset hr)
  have active := core_helper_positive core minimal vc wc narrow
  have cap := helperCount_le core
  have literals := decision_occurrences rows valid width narrow
  have slots := SupportCompression.literals_le_width rows width
  refine ⟨by omega,?_,literals⟩
  by_cases many : 2≤rows.length
  · exact many
  · have small : rows.length≤1 := by omega
    have bound : k*rows.length≤k := by simpa using Nat.mul_le_mul_left k small
    omega

/-- A finite proof utility; exhaustive helper enumeration is exponential in h.
    No polynomial reduction-time claim is attached to this minimizer. -/
def finiteCore {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h))) : Formula (Sum (Fin n) (Fin h)) :=
  FiniteCores.minimize zeroHolds (CanonicalColumns.columns h).values rows

theorem finite_core_correct {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h))) (valid : ZeroHot rows) :
    (finiteCore rows).Sublist rows ∧ Minimal zeroHolds (finiteCore rows) ∧ ZeroHot (finiteCore rows) := by
  obtain ⟨sub,minimal⟩ := FiniteCores.minimize_correct zeroHolds (CanonicalColumns.columns h).values
    (CanonicalColumns.columns h).complete rows valid.1
  exact ⟨sub,minimal,minimal.1,fun j => sat_sublist (hotHolds j) sub (valid.2 j)⟩

/-- In a core with at least two clauses, each row must depend on a helper.
    A boundary-only row is constantly false at zero and would be a smaller
    unsatisfiable singleton. -/
theorem row_private {n : Nat} {H : Type} (rows : Formula (Sum (Fin n) H))
    (minimal : Minimal zeroHolds rows) (many : 2≤rows.length)
    (row : List (Signed (Sum (Fin n) H))) (hr : row ∈ rows) :
    ∃ lit ∈ row, ∃ v : H, lit.var=Sum.inr v := by
  classical
  apply Classical.byContradiction
  intro no
  have bad : Unsat zeroHolds [row] := by
    intro y
    have absent : ∀ lit ∈ row, lit.eval (Sum.elim (fun _ => false) y)=false := by
      intro lit hl
      cases var : lit.var with
      | inl j =>
        have sign := no_negative_port rows minimal row hr lit hl j var
        simp [Signed.eval,var,sign]
      | inr v => exact False.elim (no ⟨lit,hl,v,var⟩)
    simpa [accepts,zeroHolds,value,rowTruth,List.any_eq_false] using absent
  have sat := minimal.2 [row] (List.singleton_sublist.mpr hr) (by simp; omega)
  exact (unsat_iff_not_sat zeroHolds [row]).mp bad sat

end NPFormal.RetainedCores
