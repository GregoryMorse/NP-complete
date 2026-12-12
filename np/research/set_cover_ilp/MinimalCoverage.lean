import SetCoverILP
import NPFormal.GraphSubset.OrCubeBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MinimalCoverage
open FiniteRegions

abbrev Support (n : Nat) := Fin n → Bool

def included {n : Nat} (a b : Support n) : Prop := ∀ i, a i=true → b i=true
def meets {n : Nat} (r w : Support n) : Prop := ∃ i, r i=true ∧ w i=true
def covers {n : Nat} (rows : List (Support n)) (w : Support n) : Prop :=
  ∀ r ∈ rows, meets r w

local instance {n : Nat} (a b : Support n) : Decidable (included a b) := by
  unfold included
  infer_instance

local instance {n : Nat} : BEq (Support n) := ⟨fun a b => decide (a=b)⟩
local instance {n : Nat} : LawfulBEq (Support n) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def minimal {n : Nat} (rows : List (Support n)) (r : Support n) : Prop :=
  r ∈ rows ∧ ∀ s ∈ rows, included s r → r=s

local instance {n : Nat} (rows : List (Support n)) (r : Support n) : Decidable (minimal rows r) := by
  unfold minimal
  infer_instance

def frontier {n : Nat} (rows : List (Support n)) : List (Support n) :=
  rows.eraseDups.filter fun r => decide (minimal rows r)

theorem frontier_member {n : Nat} (rows : List (Support n)) (r : Support n) :
    r ∈ frontier rows ↔ minimal rows r := by
  simp only [frontier,List.mem_filter,List.mem_eraseDups,decide_eq_true_eq]
  exact ⟨And.right,fun m => ⟨m.1,m⟩⟩

private theorem dedup {A : Type} [BEq A] [LawfulBEq A] (row : List A) : row.eraseDups.Nodup := by
  match row with
  | [] => simp
  | a::rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,dedup (rest.filter fun b => !(b==a))⟩
    intro present
    simpa using (List.mem_filter.mp (List.mem_eraseDups.mp present)).2
termination_by row.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem frontier_nodup {n : Nat} (rows : List (Support n)) : (frontier rows).Nodup :=
  (dedup rows).filter _

theorem empty_frontier {n : Nat} (rows : List (Support n))
    (missing : (fun _ : Fin n => false) ∈ rows) :
    frontier rows = [fun _ => false] := by
  have hit : (fun _ : Fin n => false) ∈ frontier rows := (frontier_member rows _).mpr
    ⟨missing,fun r _ inside => by
      funext i
      cases h : r i with
      | false => rfl
      | true => cases inside i h⟩
  have onlyEmpty : ∀ r ∈ frontier rows, r = (fun _ => false) := by
    intro r member
    exact ((frontier_member rows r).mp member).2 _ missing (by intro i h; cases h)
  have same := (List.perm_ext_iff_of_nodup (frontier_nodup rows) (by simp)).mpr
    (fun r => ⟨fun h => List.mem_singleton.mpr (onlyEmpty r h),
      fun h => (List.mem_singleton.mp h).symm ▸ hit⟩)
  exact List.perm_singleton.mp same

/-- A positive obligation follows from a positive conjunction exactly when
    some original obligation is contained in it. -/
theorem implication {n : Nat} (rows : List (Support n)) (r : Support n) :
    (∀ w, covers rows w → meets r w) ↔ ∃ s ∈ rows, included s r := by
  classical
  constructor
  · intro entails
    by_cases found : ∃ s ∈ rows, included s r
    · exact found
    · let refute := fun i => !(r i)
      have valid : covers rows refute := by
        intro s member
        apply Classical.byContradiction
        intro misses
        apply found
        refine ⟨s,member,fun i selected => ?_⟩
        cases value : r i with
        | true => rfl
        | false => exact (misses ⟨i,selected,by simp [refute,value]⟩).elim
      obtain ⟨i,selected,impossible⟩ := entails refute valid
      simp [refute,selected] at impossible
  · rintro ⟨s,member,inside⟩ w accepted
    obtain ⟨i,selected,word⟩ := accepted s member
    exact ⟨i,inside i selected,word⟩

theorem strict_card {n : Nat} {s r : Support n} (inside : included s r) (differs : r≠s) :
    card (List.finRange n) s < card (List.finRange n) r := by
  have le : ∀ i ∈ List.finRange n, indicator (s i) ≤ indicator (r i) := by
    intro i _
    cases hs : s i with
    | false => simp [indicator,hs]
    | true => simp [indicator,hs,inside i hs]
  have bound := mass_le (List.finRange n) _ _ le
  rw [← card_mass,← card_mass] at bound
  refine Nat.lt_of_le_of_ne bound ?_
  intro same
  apply differs
  funext i
  rw [card_mass,card_mass] at same
  have equal := mass_equal (List.finRange n) _ _ le same i (List.mem_finRange i)
  cases a : s i <;> cases b : r i <;> simp [indicator,a,b] at *

theorem minimal_below {n : Nat} (rows : List (Support n)) (r : Support n) (member : r ∈ rows) :
    ∃ s ∈ frontier rows, included s r := by
  classical
  induction eq : card (List.finRange n) r using Nat.strongRecOn generalizing r with
  | ind size ih =>
    by_cases m : minimal rows r
    · exact ⟨r,(frontier_member rows r).mpr m,fun _ => id⟩
    · have better : ∃ s ∈ rows, included s r ∧ r≠s := by
        apply Classical.byContradiction
        intro none
        apply m
        refine ⟨member,fun s present inside => ?_⟩
        exact Classical.byContradiction (fun diff => none ⟨s,present,inside,diff⟩)
      obtain ⟨s,present,inside,neq⟩ := better
      have small := strict_card inside neq
      rw [eq] at small
      obtain ⟨t,offered,below⟩ := ih _ small s present rfl
      exact ⟨t,offered,fun i active => inside i (below i active)⟩

theorem same_words {n : Nat} (rows : List (Support n)) (w : Support n) :
    covers rows w ↔ covers (frontier rows) w := by
  constructor
  · intro h r m
    exact h r ((frontier_member rows r).mp m).1
  · intro h r mem
    obtain ⟨s,present,inside⟩ := minimal_below rows r mem
    obtain ⟨i,active,chosen⟩ := h s present
    exact ⟨i,inside i active,chosen⟩

theorem forced_rows {n : Nat} (rows alternative : List (Support n))
    (same : ∀ w, covers rows w ↔ covers alternative w) :
    ∀ r ∈ frontier rows, r ∈ alternative := by
  intro r member
  have minimal := (frontier_member rows r).mp member
  obtain ⟨q,offered,qr⟩ := (implication alternative r).mp
    (fun w valid => ((same w).mpr valid) r minimal.1)
  obtain ⟨s,original,sq⟩ := (implication rows q).mp
    (fun w valid => ((same w).mp valid) q offered)
  have equal := minimal.2 s original (fun i active => qr i (sq i active))
  have qr' : q=r := by
    funext i
    apply Bool.eq_iff_iff.mpr
    exact ⟨qr i,fun active => sq i (equal ▸ active)⟩
  exact qr' ▸ offered

def incidences {n : Nat} (rows : List (Support n)) : List (Support n × Fin n) :=
  rows.flatMap (fun r => ((List.finRange n).filter r).map (fun i => (r,i)))

theorem incidence_length {n : Nat} (rows : List (Support n)) :
    (incidences rows).length = mass rows (card (List.finRange n)) := by
  simp [incidences,List.length_flatMap,Function.comp_def,card,mass] <;> rfl

theorem incidence_nodup {n : Nat} {rows : List (Support n)} (unique : rows.Nodup) :
    (incidences rows).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro r _
    exact ((List.nodup_finRange n).filter r).map _ (fun _ _ diff eq => diff (congrArg Prod.snd eq))
  · apply unique.imp
    intro a b different x left y right equal
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp right
    exact different (congrArg Prod.fst equal)

theorem simultaneous_minimum {n : Nat} (rows alternative : List (Support n))
    (same : ∀ w, covers rows w ↔ covers alternative w) :
    (frontier rows).length ≤ alternative.length ∧
      mass (frontier rows) (card (List.finRange n)) ≤ mass alternative (card (List.finRange n)) := by
  have forced := forced_rows rows alternative same
  refine ⟨(frontier_nodup rows).length_le_of_subset forced,?_⟩
  rw [← incidence_length,← incidence_length]
  apply (incidence_nodup (frontier_nodup rows)).length_le_of_subset
  intro pair seen
  obtain ⟨r,member,inside⟩ := List.mem_flatMap.mp seen
  exact List.mem_flatMap.mpr ⟨r,forced r member,inside⟩

def columns (p : SetInstance) : List (Support p.rows) :=
  (List.finRange p.elements).map p.incidence

abbrev output (p : SetInstance) : SetInstance :=
  let obligations := frontier (columns p)
  ⟨obligations.length,p.rows,obligations.get,p.bound⟩

theorem columns_semantics (p : SetInstance) (w : Support p.rows) :
    covers (columns p) w ↔ ∀ e, meets (p.incidence e) w := by
  simp [columns,covers]

theorem emitted_columns (p : SetInstance) : columns (output p)=frontier (columns p) := by
  unfold columns
  rw [List.finRange,List.map_ofFn]
  exact List.ofFn_getElem

theorem emitted_incidences (p : SetInstance) :
    IndexedExactCover.incidences (SetCoverILP.matrix (output p)) =
      mass (frontier (columns p)) (card (List.finRange p.rows)) := by
  rw [← emitted_columns]
  simp only [columns,mass,List.map_map,Function.comp_def,IndexedExactCover.incidences,card]

theorem emitted_minimum (p : SetInstance) (alternative : List (Support p.rows))
    (same : ∀ w, covers (columns p) w ↔ covers alternative w) :
    (output p).elements ≤ alternative.length ∧
      IndexedExactCover.incidences (SetCoverILP.matrix (output p)) ≤
        mass alternative (card (List.finRange p.rows)) := by
  rw [emitted_incidences]
  exact simultaneous_minimum (columns p) alternative same

theorem semantics (p : SetInstance) (w : Support p.rows) :
    Covers p w ↔ Covers (output p) w := by
  have original := (columns_semantics p w).symm.trans (same_words (columns p) w)
  have target := columns_semantics (output p) w
  rw [emitted_columns] at target
  refine and_congr_right (fun _ => ?_)
  simpa only [meets,and_comm] using original.trans target

def reduction : ParsimoniousReduction coverProblem coverProblem where
  map := output
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (semantics p)

def coverILP : ParsimoniousReduction coverProblem BinaryILP.problem :=
  reduction.trans SetCoverILP.coverReduction

def hittingILP : ParsimoniousReduction hittingProblem BinaryILP.problem :=
  hittingToCover.trans coverILP

abbrev indexed {n : Nat} (supports : List (Support n)) (budget : Int) : SetInstance :=
  ⟨supports.length,n,supports.get,budget⟩

theorem indexed_columns {n : Nat} (supports : List (Support n)) (budget : Int) :
    columns (indexed supports budget)=supports := by
  unfold columns
  rw [List.finRange,List.map_ofFn]
  exact List.ofFn_getElem

/-- Fixed membership coordinates and budget row, allowing any equivalent
    positive coverage system and any equivalent single inequality per support. -/
theorem ilp_minimum (p : SetInstance) (alternative : List (Support p.rows))
    (replacement : Fin alternative.length → BinaryILP.Row p.rows)
    (same : ∀ w, covers (columns p) w ↔ covers alternative w)
    (correct : ∀ e w, (replacement e).lhs w ≤ (replacement e).rhs ↔
      meets (alternative.get e) w) :
    let target := coverILP.map p
    let other := SetCoverILP.fixedBudgetOutput (indexed alternative p.bound) replacement
    target.n=other.n ∧ target.rows.length ≤ other.rows.length ∧
      BinaryILP.nonzeros target ≤ BinaryILP.nonzeros other ∧
      target.coefficientBits ≤ other.coefficientBits ∧ target.rhsBits ≤ other.rhsBits ∧
      BinaryILP.payload target ≤ BinaryILP.payload other := by
  let q := indexed alternative p.bound
  let raw := SetCoverILP.output q
  let compact := SetCoverILP.output (output p)
  let other := SetCoverILP.fixedBudgetOutput q replacement
  change compact.n=other.n ∧ compact.rows.length ≤ other.rows.length ∧
    BinaryILP.nonzeros compact ≤ BinaryILP.nonzeros other ∧
    compact.coefficientBits ≤ other.coefficientBits ∧ compact.rhsBits ≤ other.rhsBits ∧
    BinaryILP.payload compact ≤ BinaryILP.payload other
  have h := SetCoverILP.fixed_budget_minimum q replacement (fun e w => by
    simpa only [meets,and_comm] using correct e w)
  change raw.n=other.n ∧ raw.rows.length=other.rows.length ∧
    BinaryILP.nonzeros raw ≤ BinaryILP.nonzeros other ∧ raw.coefficientBits ≤ other.coefficientBits ∧
    raw.rhsBits ≤ other.rhsBits ∧ BinaryILP.payload raw ≤ BinaryILP.payload other at h
  obtain ⟨rowBound,supportBound⟩ := emitted_minimum p alternative same
  have rows : compact.rows.length ≤ raw.rows.length := by
    change (SetCoverILP.output (output p)).rows.length ≤ (SetCoverILP.output q).rows.length
    rw [SetCoverILP.row_count,SetCoverILP.row_count]
    exact Nat.add_le_add_right rowBound 1
  have incidence : IndexedExactCover.incidences (SetCoverILP.matrix q) =
      mass alternative (card (List.finRange p.rows)) := by
    rw [← indexed_columns alternative p.bound]
    change IndexedExactCover.incidences (SetCoverILP.matrix q) =
      mass (columns q) (card (List.finRange p.rows))
    simp only [columns,mass,List.map_map,Function.comp_def,IndexedExactCover.incidences,card]
    rfl
  have supports : BinaryILP.nonzeros compact ≤ BinaryILP.nonzeros raw := by
    change BinaryILP.nonzeros (SetCoverILP.output (output p)) ≤ BinaryILP.nonzeros (SetCoverILP.output q)
    rw [SetCoverILP.nonzero_count,SetCoverILP.nonzero_count,incidence]
    exact Nat.add_le_add_right supportBound p.rows
  have coeff : compact.coefficientBits=raw.coefficientBits := by
    change (SetCoverILP.output (output p)).coefficientBits=(SetCoverILP.output q).coefficientBits
    rw [SetCoverILP.coefficient_width,SetCoverILP.coefficient_width]
  have rhs : compact.rhsBits=raw.rhsBits := by
    change (SetCoverILP.output (output p)).rhsBits=(SetCoverILP.output q).rhsBits
    rw [SetCoverILP.rhs_width,SetCoverILP.rhs_width]
  refine ⟨rfl,Nat.le_trans rows (Nat.le_of_eq h.2.1),Nat.le_trans supports h.2.2.1,
    coeff ▸ h.2.2.2.1,rhs ▸ h.2.2.2.2.1,?_⟩
  apply Nat.le_trans ?_ h.2.2.2.2.2
  change p.rows * compact.rows.length * compact.coefficientBits + compact.rows.length * compact.rhsBits ≤
      p.rows * raw.rows.length * raw.coefficientBits + raw.rows.length * raw.rhsBits
  rw [coeff,rhs]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rows)) (Nat.mul_le_mul_right _ rows)

end NPFormal.MinimalCoverage
