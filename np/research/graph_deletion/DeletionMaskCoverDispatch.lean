import DeletionSignedCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionMaskCoverDispatch
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind slots)
open DeletionCycleCNF (HitsCycles)
open DeletionCycleAttach (Source)
open DeletionSignedCNF (CoverView Selection SignedSource shiftSource naturalize coverDispatch fallback)
open DeletionFallbackCNF (Clean noCut no_cut_iff)
open DeletionFallbackSelector (BudgetRequest GraphRequest)
open DeletionConstantCNF (blank)
open TightCoverBudget (covers selectedCount)

/-- In a mask-preserving view the witness equivalence constrains the same
    raw deletion slots on both sides. -/
structure MaskCover {n : Nat} (kind : Kind) (raw : Edges n) (k : Nat) where
  view : CoverView (Source kind raw k) (slots n raw.length kind) k
  keepsMask : ∀ w, (view.words.encode w).val = w.val

theorem mask_relation {n k : Nat} {kind : Kind} {raw : Edges n}
    (cert : MaskCover kind raw k) (w : Fin (slots n raw.length kind) → Bool) (fits : selectedCount w ≤ k) :
    HitsCycles kind raw w ↔ covers cert.view.edges (fun i => w (cert.view.core i)) := by
  constructor
  · intro valid
    let src : Source kind raw k := ⟨w,fits,valid⟩
    have covered := (cert.view.words.encode src).property.1
    rw [cert.keepsMask src] at covered
    exact covered
  · intro covered
    let dst : DeletionCoverSlots.Raw cert.view.edges cert.view.core k := ⟨w,covered,fits⟩
    let src := cert.view.words.decode dst
    have same : src.val = w := (cert.keepsMask src).symm.trans
      (congrArg Subtype.val (cert.view.words.encode_decode dst))
    have valid := src.property.2
    rw [same] at valid
    exact valid

theorem blank_cover_iff {n : Nat} (edges : Edges n) : covers edges blank ↔ edges = [] := by
  cases edges with
  | nil => simp [covers]
  | cons e tail =>
    constructor
    · intro covered
      have impossible := covered e List.mem_cons_self
      simp [blank] at impossible
    · intro impossible
      cases impossible

/-- A checked view decides whether the empty deletion mask works by the
    emptiness of its base-edge list. This needs no reachability circuit. -/
theorem no_cut_eq_empty {n k : Nat} {kind : Kind} {raw : Edges n}
    (shape : Clean kind raw) (cert : MaskCover kind raw k) :
    noCut kind raw = cert.view.edges.isEmpty := by
  have fits : selectedCount (blank : Fin (slots n raw.length kind) → Bool) ≤ k := by
    exact Eq.mpr (congrArg (fun count : Nat => count <= k) (DeletionConstantCNF.blank_count _)) (Nat.zero_le k)
  have verdict : noCut kind raw = true ↔ cert.view.edges = [] := by
    exact (no_cut_iff kind raw shape).trans ((mask_relation cert blank fits).trans (blank_cover_iff _))
  cases measured : noCut kind raw <;> cases edges : cert.view.edges <;>
    simp [measured,edges] at verdict ⊢

def compileKnown {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (positive : 0 < k) (cert : MaskCover kind raw k.toNat)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    Selection (SignedSource kind raw k) narrow :=
  have law : cert.view.edges.isEmpty = true ↔ HitsCycles kind raw blank := by
    rw [← no_cut_eq_empty shape cert]
    exact no_cut_iff kind raw shape
  let plan := if cert.view.edges.isEmpty then
    fallback kind raw shape k.toNat budget graph narrow cert.view.edges.isEmpty law
    else coverDispatch cert.view budget narrow
  shiftSource (naturalize kind raw k (by omega)) plan

theorem compile_known_eq {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (positive : 0 < k) (nonempty : 0 < slots n raw.length kind) (cert : MaskCover kind raw k.toNat)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    compileKnown kind raw shape k positive cert budget graph narrow =
      DeletionSignedCNF.compile kind raw shape k (fun _ => some cert.view) budget graph narrow := by
  have nonnegative : ¬ k < 0 := by omega
  have nonzero : ¬ k = 0 := by omega
  have live : ¬ slots n raw.length kind = 0 := by omega
  cases observed : cert.view.edges.isEmpty <;>
    have predicted := (no_cut_eq_empty shape cert).trans observed <;>
    simp [compileKnown,DeletionSignedCNF.compile,nonnegative,live,nonzero,observed,predicted]

def compile {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (supply : Unit → Option (MaskCover kind raw k.toNat))
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    Selection (SignedSource kind raw k) narrow :=
  if active : 0 < k ∧ 0 < slots n raw.length kind then
    match supply () with
    | none => DeletionSignedCNF.compile kind raw shape k (fun _ => none) budget graph narrow
    | some cert => compileKnown kind raw shape k active.1 cert budget graph narrow
  else
    DeletionSignedCNF.compile kind raw shape k (fun _ => (supply ()).map MaskCover.view) budget graph narrow

theorem compile_agrees {n : Nat} (kind : Kind) (raw : Edges n) (shape : Clean kind raw) (k : Int)
    (supply : Unit → Option (MaskCover kind raw k.toNat))
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    compile kind raw shape k supply budget graph narrow =
      DeletionSignedCNF.compile kind raw shape k (fun _ => (supply ()).map MaskCover.view) budget graph narrow := by
  unfold compile
  by_cases active : 0 < k ∧ 0 < slots n raw.length kind
  · rw [dite_eq_left active]
    cases found : supply () with
    | none => simp
    | some cert =>
      simpa only [found,Option.map_some] using compile_known_eq kind raw shape k active.1 active.2 cert budget graph narrow
  · rw [dite_eq_right active]

end NPFormal.DeletionMaskCoverDispatch
