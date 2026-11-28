import NPFormal.CoverExamples
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace NPFormal.GlobalExamples
open GadgetSubstitution TemplateBridge CanonicalColumns CoverExamples
def orExactOneBoundary (r : Fin 4) (i : Fin 3) : Bool :=
  (#[0,5,6,7][r.val]?.getD 0).testBit i.val
def orExactOneRelation (x : Fin 3 → Bool) : Bool := x 2 == (x 0 || x 1)
def orExactOneDomain (_x : Fin 3 → Bool) : Bool := true
def orExactOneSelectedCode (r : Fin 4) : Nat := #[128,213,230,7][r.val]?.getD 0
def orExactOneEncodeVar : TargetVars orExactOneBoundary → Fin 8
  | .inl i => ⟨i.val,by have h := i.isLt; omega⟩
  | .inr i => ⟨3+i.val,by
      have h := i.isLt; have size : (missing orExactOneBoundary).length = 5 := by decide +kernel
      omega⟩
theorem orExactOnePositive : ∀ r, orExactOneDomain (orExactOneBoundary r) = true ∧ orExactOneRelation (orExactOneBoundary r) = true := by decide +kernel
theorem orExactOneCompleteChecked : ((columns 3).values.all (fun x =>
    if orExactOneDomain x && orExactOneRelation x then (List.finRange 4).any (fun r => decide (orExactOneBoundary r = x)) else true)) = true := by decide +kernel
theorem orExactOneCompleteRows (x : Fin 3 → Bool) (hd : orExactOneDomain x = true) (hr : orExactOneRelation x = true) :
    ∃ r, orExactOneBoundary r = x := by
  have h := List.all_eq_true.mp orExactOneCompleteChecked x ((columns 3).complete x)
  simp only [hd,hr,Bool.true_and,↓reduceIte] at h
  obtain ⟨r,_,he⟩ := List.any_eq_true.mp h
  exact ⟨r,of_decide_eq_true he⟩
theorem orExactOneMatrix : ∀ r v, world 8 (orExactOneSelectedCode r) (orExactOneEncodeVar v) = canonical orExactOneBoundary r v := by
  have ports : ∀ (r : Fin 4) (i : Fin 3),
      world 8 (orExactOneSelectedCode r) (orExactOneEncodeVar (.inl i)) = canonical orExactOneBoundary r (.inl i) := by decide +kernel
  have helpers : ∀ (r : Fin 4) (i : Fin (missing orExactOneBoundary).length),
      world 8 (orExactOneSelectedCode r) (orExactOneEncodeVar (.inr i)) = canonical orExactOneBoundary r (.inr i) := by decide +kernel
  intro r v; cases v with
  | inl i => exact ports r i
  | inr i => exact helpers r i
theorem orExactOneBadChecked : orExactOneBad.all (fun u =>
    orExactOneDomain (fun i => world 8 u (orExactOneEncodeVar (.inl i))) &&
    !(orExactOneRelation (fun i => world 8 u (orExactOneEncodeVar (.inl i))))) = true := by decide +kernel
theorem orExactOneBadSound (u : Nat) (hu : u ∈ orExactOneBad) :
    orExactOneDomain (fun i => world 8 u (orExactOneEncodeVar (.inl i))) = true ∧
    ¬ orExactOneRelation (fun i => world 8 u (orExactOneEncodeVar (.inl i))) = true := by
  have raw := List.all_eq_true.mp orExactOneBadChecked u hu
  have h : orExactOneDomain (fun i => world 8 u (orExactOneEncodeVar (.inl i))) = true ∧ orExactOneRelation (fun i => world 8 u (orExactOneEncodeVar (.inl i))) = false := by simpa using raw
  refine ⟨h.1,?_⟩
  intro contra; simp [contra] at h
/-- Global helper-count bound for this explicitly stated signed-triple template. -/
theorem orExactOneAllHelpers : ∀ (H : Type) (rows : Formula (Sum (Fin 3) H)),
    (∀ row ∈ rows, row.length = 3) →
    RealizesOn .exactOne rows (fun x => orExactOneRelation x = true) (fun x => orExactOneDomain x = true) →
    3 ≤ rows.length :=
  TemplateBridge.all_helper_lower_bound .exactOne orExactOneBoundary (fun x => orExactOneRelation x = true)
    (fun x => orExactOneDomain x = true) orExactOnePositive orExactOneCompleteRows orExactOneEncodeVar orExactOneSelectedCode
    orExactOneBad orExactOneMatrix orExactOneBadSound orExactOneKills 7 3 orExactOneRepresent
    (by change reflection .exactOne orExactOneSelected orExactOneBad orExactOneKills 7 orExactOneRepresent = true; exact orExactOneReflection)
    orExactOneTrace orExactOneChecked
def xorExactOneBoundary (r : Fin 4) (i : Fin 3) : Bool :=
  (#[0,3,5,6][r.val]?.getD 0).testBit i.val
def xorExactOneRelation (x : Fin 3 → Bool) : Bool := x 2 == Bool.xor (x 0) (x 1)
def xorExactOneDomain (_x : Fin 3 → Bool) : Bool := true
def xorExactOneSelectedCode (r : Fin 4) : Nat := #[144,163,197,6][r.val]?.getD 0
def xorExactOneEncodeVar : TargetVars xorExactOneBoundary → Fin 8
  | .inl i => ⟨i.val,by have h := i.isLt; omega⟩
  | .inr i => ⟨3+i.val,by
      have h := i.isLt; have size : (missing xorExactOneBoundary).length = 5 := by decide +kernel
      omega⟩
theorem xorExactOnePositive : ∀ r, xorExactOneDomain (xorExactOneBoundary r) = true ∧ xorExactOneRelation (xorExactOneBoundary r) = true := by decide +kernel
theorem xorExactOneCompleteChecked : ((columns 3).values.all (fun x =>
    if xorExactOneDomain x && xorExactOneRelation x then (List.finRange 4).any (fun r => decide (xorExactOneBoundary r = x)) else true)) = true := by decide +kernel
theorem xorExactOneCompleteRows (x : Fin 3 → Bool) (hd : xorExactOneDomain x = true) (hr : xorExactOneRelation x = true) :
    ∃ r, xorExactOneBoundary r = x := by
  have h := List.all_eq_true.mp xorExactOneCompleteChecked x ((columns 3).complete x)
  simp only [hd,hr,Bool.true_and,↓reduceIte] at h
  obtain ⟨r,_,he⟩ := List.any_eq_true.mp h
  exact ⟨r,of_decide_eq_true he⟩
theorem xorExactOneMatrix : ∀ r v, world 8 (xorExactOneSelectedCode r) (xorExactOneEncodeVar v) = canonical xorExactOneBoundary r v := by
  have ports : ∀ (r : Fin 4) (i : Fin 3),
      world 8 (xorExactOneSelectedCode r) (xorExactOneEncodeVar (.inl i)) = canonical xorExactOneBoundary r (.inl i) := by decide +kernel
  have helpers : ∀ (r : Fin 4) (i : Fin (missing xorExactOneBoundary).length),
      world 8 (xorExactOneSelectedCode r) (xorExactOneEncodeVar (.inr i)) = canonical xorExactOneBoundary r (.inr i) := by decide +kernel
  intro r v; cases v with
  | inl i => exact ports r i
  | inr i => exact helpers r i
theorem xorExactOneBadChecked : xorExactOneBad.all (fun u =>
    xorExactOneDomain (fun i => world 8 u (xorExactOneEncodeVar (.inl i))) &&
    !(xorExactOneRelation (fun i => world 8 u (xorExactOneEncodeVar (.inl i))))) = true := by decide +kernel
theorem xorExactOneBadSound (u : Nat) (hu : u ∈ xorExactOneBad) :
    xorExactOneDomain (fun i => world 8 u (xorExactOneEncodeVar (.inl i))) = true ∧
    ¬ xorExactOneRelation (fun i => world 8 u (xorExactOneEncodeVar (.inl i))) = true := by
  have raw := List.all_eq_true.mp xorExactOneBadChecked u hu
  have h : xorExactOneDomain (fun i => world 8 u (xorExactOneEncodeVar (.inl i))) = true ∧ xorExactOneRelation (fun i => world 8 u (xorExactOneEncodeVar (.inl i))) = false := by simpa using raw
  refine ⟨h.1,?_⟩
  intro contra; simp [contra] at h
/-- Global helper-count bound for this explicitly stated signed-triple template. -/
theorem xorExactOneAllHelpers : ∀ (H : Type) (rows : Formula (Sum (Fin 3) H)),
    (∀ row ∈ rows, row.length = 3) →
    RealizesOn .exactOne rows (fun x => xorExactOneRelation x = true) (fun x => xorExactOneDomain x = true) →
    3 ≤ rows.length :=
  TemplateBridge.all_helper_lower_bound .exactOne xorExactOneBoundary (fun x => xorExactOneRelation x = true)
    (fun x => xorExactOneDomain x = true) xorExactOnePositive xorExactOneCompleteRows xorExactOneEncodeVar xorExactOneSelectedCode
    xorExactOneBad xorExactOneMatrix xorExactOneBadSound xorExactOneKills 7 3 xorExactOneRepresent
    (by change reflection .exactOne xorExactOneSelected xorExactOneBad xorExactOneKills 7 xorExactOneRepresent = true; exact xorExactOneReflection)
    xorExactOneTrace xorExactOneChecked
def orNAEBoundary (r : Fin 4) (i : Fin 4) : Bool :=
  (#[0,5,6,7][r.val]?.getD 0).testBit i.val
def orNAERelation (x : Fin 4 → Bool) : Bool := x 2 == (x 0 || x 1)
def orNAEDomain (_x : Fin 4 → Bool) : Bool := !(_x 3)
def orNAESelectedCode (r : Fin 4) : Nat := #[128,213,230,7][r.val]?.getD 0
def orNAEEncodeVar : TargetVars orNAEBoundary → Fin 8
  | .inl i => ⟨i.val,by have h := i.isLt; omega⟩
  | .inr i => ⟨4+i.val,by
      have h := i.isLt; have size : (missing orNAEBoundary).length = 4 := by decide +kernel
      omega⟩
theorem orNAEPositive : ∀ r, orNAEDomain (orNAEBoundary r) = true ∧ orNAERelation (orNAEBoundary r) = true := by decide +kernel
theorem orNAECompleteChecked : ((columns 4).values.all (fun x =>
    if orNAEDomain x && orNAERelation x then (List.finRange 4).any (fun r => decide (orNAEBoundary r = x)) else true)) = true := by decide +kernel
theorem orNAECompleteRows (x : Fin 4 → Bool) (hd : orNAEDomain x = true) (hr : orNAERelation x = true) :
    ∃ r, orNAEBoundary r = x := by
  have h := List.all_eq_true.mp orNAECompleteChecked x ((columns 4).complete x)
  simp only [hd,hr,Bool.true_and,↓reduceIte] at h
  obtain ⟨r,_,he⟩ := List.any_eq_true.mp h
  exact ⟨r,of_decide_eq_true he⟩
theorem orNAEMatrix : ∀ r v, world 8 (orNAESelectedCode r) (orNAEEncodeVar v) = canonical orNAEBoundary r v := by
  have ports : ∀ (r : Fin 4) (i : Fin 4),
      world 8 (orNAESelectedCode r) (orNAEEncodeVar (.inl i)) = canonical orNAEBoundary r (.inl i) := by decide +kernel
  have helpers : ∀ (r : Fin 4) (i : Fin (missing orNAEBoundary).length),
      world 8 (orNAESelectedCode r) (orNAEEncodeVar (.inr i)) = canonical orNAEBoundary r (.inr i) := by decide +kernel
  intro r v; cases v with
  | inl i => exact ports r i
  | inr i => exact helpers r i
theorem orNAEBadChecked : orNAEBad.all (fun u =>
    orNAEDomain (fun i => world 8 u (orNAEEncodeVar (.inl i))) &&
    !(orNAERelation (fun i => world 8 u (orNAEEncodeVar (.inl i))))) = true := by decide +kernel
theorem orNAEBadSound (u : Nat) (hu : u ∈ orNAEBad) :
    orNAEDomain (fun i => world 8 u (orNAEEncodeVar (.inl i))) = true ∧
    ¬ orNAERelation (fun i => world 8 u (orNAEEncodeVar (.inl i))) = true := by
  have raw := List.all_eq_true.mp orNAEBadChecked u hu
  have h : orNAEDomain (fun i => world 8 u (orNAEEncodeVar (.inl i))) = true ∧ orNAERelation (fun i => world 8 u (orNAEEncodeVar (.inl i))) = false := by simpa using raw
  refine ⟨h.1,?_⟩
  intro contra; simp [contra] at h
/-- Global helper-count bound for this explicitly stated signed-triple template. -/
theorem orNAEAllHelpers : ∀ (H : Type) (rows : Formula (Sum (Fin 4) H)),
    (∀ row ∈ rows, row.length = 3) →
    RealizesOn .nae rows (fun x => orNAERelation x = true) (fun x => orNAEDomain x = true) →
    3 ≤ rows.length :=
  TemplateBridge.all_helper_lower_bound .nae orNAEBoundary (fun x => orNAERelation x = true)
    (fun x => orNAEDomain x = true) orNAEPositive orNAECompleteRows orNAEEncodeVar orNAESelectedCode
    orNAEBad orNAEMatrix orNAEBadSound orNAEKills 48 3 orNAERepresent
    (by change reflection .nae orNAESelected orNAEBad orNAEKills 48 orNAERepresent = true; exact orNAEReflection)
    orNAETrace orNAEChecked
def xorNAEBoundary (r : Fin 4) (i : Fin 4) : Bool :=
  (#[0,3,5,6][r.val]?.getD 0).testBit i.val
def xorNAERelation (x : Fin 4 → Bool) : Bool := x 2 == Bool.xor (x 0) (x 1)
def xorNAEDomain (_x : Fin 4 → Bool) : Bool := !(_x 3)
def xorNAESelectedCode (r : Fin 4) : Nat := #[144,163,197,6][r.val]?.getD 0
def xorNAEEncodeVar : TargetVars xorNAEBoundary → Fin 8
  | .inl i => ⟨i.val,by have h := i.isLt; omega⟩
  | .inr i => ⟨4+i.val,by
      have h := i.isLt; have size : (missing xorNAEBoundary).length = 4 := by decide +kernel
      omega⟩
theorem xorNAEPositive : ∀ r, xorNAEDomain (xorNAEBoundary r) = true ∧ xorNAERelation (xorNAEBoundary r) = true := by decide +kernel
theorem xorNAECompleteChecked : ((columns 4).values.all (fun x =>
    if xorNAEDomain x && xorNAERelation x then (List.finRange 4).any (fun r => decide (xorNAEBoundary r = x)) else true)) = true := by decide +kernel
theorem xorNAECompleteRows (x : Fin 4 → Bool) (hd : xorNAEDomain x = true) (hr : xorNAERelation x = true) :
    ∃ r, xorNAEBoundary r = x := by
  have h := List.all_eq_true.mp xorNAECompleteChecked x ((columns 4).complete x)
  simp only [hd,hr,Bool.true_and,↓reduceIte] at h
  obtain ⟨r,_,he⟩ := List.any_eq_true.mp h
  exact ⟨r,of_decide_eq_true he⟩
theorem xorNAEMatrix : ∀ r v, world 8 (xorNAESelectedCode r) (xorNAEEncodeVar v) = canonical xorNAEBoundary r v := by
  have ports : ∀ (r : Fin 4) (i : Fin 4),
      world 8 (xorNAESelectedCode r) (xorNAEEncodeVar (.inl i)) = canonical xorNAEBoundary r (.inl i) := by decide +kernel
  have helpers : ∀ (r : Fin 4) (i : Fin (missing xorNAEBoundary).length),
      world 8 (xorNAESelectedCode r) (xorNAEEncodeVar (.inr i)) = canonical xorNAEBoundary r (.inr i) := by decide +kernel
  intro r v; cases v with
  | inl i => exact ports r i
  | inr i => exact helpers r i
theorem xorNAEBadChecked : xorNAEBad.all (fun u =>
    xorNAEDomain (fun i => world 8 u (xorNAEEncodeVar (.inl i))) &&
    !(xorNAERelation (fun i => world 8 u (xorNAEEncodeVar (.inl i))))) = true := by decide +kernel
theorem xorNAEBadSound (u : Nat) (hu : u ∈ xorNAEBad) :
    xorNAEDomain (fun i => world 8 u (xorNAEEncodeVar (.inl i))) = true ∧
    ¬ xorNAERelation (fun i => world 8 u (xorNAEEncodeVar (.inl i))) = true := by
  have raw := List.all_eq_true.mp xorNAEBadChecked u hu
  have h : xorNAEDomain (fun i => world 8 u (xorNAEEncodeVar (.inl i))) = true ∧ xorNAERelation (fun i => world 8 u (xorNAEEncodeVar (.inl i))) = false := by simpa using raw
  refine ⟨h.1,?_⟩
  intro contra; simp [contra] at h
/-- Global helper-count bound for this explicitly stated signed-triple template. -/
theorem xorNAEAllHelpers : ∀ (H : Type) (rows : Formula (Sum (Fin 4) H)),
    (∀ row ∈ rows, row.length = 3) →
    RealizesOn .nae rows (fun x => xorNAERelation x = true) (fun x => xorNAEDomain x = true) →
    8 ≤ rows.length :=
  TemplateBridge.all_helper_lower_bound .nae xorNAEBoundary (fun x => xorNAERelation x = true)
    (fun x => xorNAEDomain x = true) xorNAEPositive xorNAECompleteRows xorNAEEncodeVar xorNAESelectedCode
    xorNAEBad xorNAEMatrix xorNAEBadSound xorNAEKills 48 8 xorNAERepresent
    (by change reflection .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent = true; exact xorNAEReflection)
    xorNAETrace xorNAEChecked
end NPFormal.GlobalExamples
