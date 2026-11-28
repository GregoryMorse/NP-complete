import MinimalCNFSize
import NPFormal.FinitePairCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ShortResiduals
open GadgetSubstitution MinimalCores

private instance signedEq {h : Nat} : DecidableEq (Signed (Fin h)) := fun a b =>
  if sameVar : a.var=b.var then
    if sameSign : a.positive=b.positive then
      isTrue (by cases a; cases b; simp_all)
    else isFalse (fun same => sameSign (congrArg Signed.positive same))
  else isFalse (fun same => sameVar (congrArg Signed.var same))

/-- Only short residuals consume port slots. Canonicalize their ordering
    and collapse repeated literals while preserving their truth values. -/
def canonical {h : Nat} : List (Signed (Fin h)) → List (Signed (Fin h))
  | [a,b] =>
    if a=b then [a] else if b.var.val<a.var.val then [b,a] else [a,b]
  | row => row

theorem nonincrease {h : Nat} (row : List (Signed (Fin h))) :
    (canonical row).length≤row.length := by
  match row with
  | [] => simp [canonical]
  | [a] => simp [canonical]
  | [a,b] =>
    by_cases same : a=b
    · simp [canonical,same]
    · by_cases reverse : b.var.val<a.var.val <;> simp [canonical,same,reverse]
  | a::b::c::rest => simp [canonical]

theorem evaluate_same {h : Nat} (row : List (Signed (Fin h))) (w : Fin h → Bool) :
    CNFCubes.clause (canonical row) w=CNFCubes.clause row w := by
  match row with
  | [] => rfl
  | [a] => rfl
  | [a,b] =>
    by_cases same : a=b
    · subst b
      simp [canonical,CNFCubes.clause,rowTruth]
    · by_cases flip : b.var.val<a.var.val
      · simp [canonical,CNFCubes.clause,rowTruth,same,flip,Bool.or_comm]
      · simp [canonical,same,flip]
  | a::b::c::rest => rfl

theorem retains_minimality {h : Nat} (rows : Formula (Fin h))
    (minimal : Minimal CNFCubes.clause rows) : Minimal CNFCubes.clause (rows.map canonical) := by
  have same (xs : Formula (Fin h)) (w : Fin h → Bool) :
      accepts CNFCubes.clause (xs.map canonical) w=accepts CNFCubes.clause xs w := by
    simp only [accepts,List.all_map,Function.comp_def,evaluate_same]
  refine ⟨fun w => (same rows w).trans (minimal.1 w),?_⟩
  intro ys sub short
  obtain ⟨original,originalSub,rfl⟩ := List.sublist_map_iff.mp sub
  simp only [List.length_map] at short
  obtain ⟨w,good⟩ := minimal.2 original originalSub short
  exact ⟨w,(same original w).trans good⟩

private theorem opposite_pair {h : Nat} (a b : Signed (Fin h)) (sameVar : a.var=b.var)
    (distinct : a≠b) (w : Fin h → Bool) : CNFCubes.clause [a,b] w=true := by
  cases a with
  | mk av sa =>
    cases b with
    | mk bv sb =>
      change av=bv at sameVar
      subst bv
      cases sa <;> cases sb <;> simp_all [CNFCubes.clause,rowTruth,Signed.eval]

/-- Length-two canonical rows either have increasing labels or are
    tautologies. Minimality will exclude the latter. -/
theorem binary_shape {h : Nat} (row : List (Signed (Fin h))) (two : (canonical row).length=2) :
    ∃ a b,canonical row=[a,b] ∧
      (a.var.val<b.var.val ∨ ∀ w,CNFCubes.clause [a,b] w=true) := by
  match row with
  | [] => simp [canonical] at two
  | [a] => simp [canonical] at two
  | a::b::c::rest => simp [canonical] at two
  | [a,b] =>
    by_cases same : a=b
    · simp [canonical,same] at two
    · by_cases reverse : b.var.val<a.var.val
      · exact ⟨b,a,by simp [canonical,same,reverse],Or.inl reverse⟩
      · have output : canonical [a,b]=[a,b] := by simp [canonical,same,reverse]
        refine ⟨a,b,output,?_⟩
        by_cases forward : a.var.val<b.var.val
        · exact Or.inl forward
        · exact Or.inr (opposite_pair a b (Fin.ext (by omega)) same)

end NPFormal.ShortResiduals
