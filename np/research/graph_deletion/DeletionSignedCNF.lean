import DeletionCoverSlots
import DeletionFallbackCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionSignedCNF
open TightCoverBudget (selectedCount)
open DeletionCliqueBudget (cliques adjacent)
open DeletionCycleGraph (Edges)
open DeletionCycleSearch (Kind slots)
open DeletionCycleCNF (HitsCycles)
open DeletionCycleAttach (Source)
open DeletionFallbackCNF (Clean target tape)
open DeletionFallbackSelector (BudgetRequest GraphRequest Candidate)
open DeletionCoverDispatch (Encoding)

abbrev SignedSource {n : Nat} (kind : Kind) (es : Edges n) (k : Int) :=
  DeletionConstantCNF.SignedWords (HitsCycles kind es) k

def naturalize {n : Nat} (kind : Kind) (es : Edges n) (k : Int) (nonnegative : 0 ≤ k) :
    WitnessEquiv (SignedSource kind es k) (Source kind es k.toNat) :=
  (WitnessEquiv.refl _).restrict _ _ (fun w => by
    change (HitsCycles kind es w ∧ (selectedCount w : Int) ≤ k) ↔
      selectedCount w ≤ k.toNat ∧ HitsCycles kind es w
    have bound : (selectedCount w : Int) ≤ k ↔ selectedCount w ≤ k.toNat := by omega
    exact and_comm.trans (and_congr bound Iff.rfl))

theorem empty_hits {n : Nat} (kind : Kind) (es : Edges n) (empty : slots n es.length kind = 0) :
    HitsCycles kind es DeletionConstantCNF.blank := by
  intro row eligible
  obtain ⟨p,h,_,_,_,_,_⟩ := eligible
  cases kind with
  | directedVertex =>
    have live := p.anchor.isLt
    simp only [slots] at empty
    omega
  | directedArc =>
    have live := h.2.isLt
    simp only [slots] at empty
    omega
  | forest =>
    have live := p.anchor.isLt
    simp only [slots] at empty
    omega
  | odd =>
    have live := p.anchor.isLt
    simp only [slots] at empty
    omega

def emptyEncoding {n : Nat} (kind : Kind) (es : Edges n) (k : Int)
    (nonnegative : 0 ≤ k) (empty : slots n es.length kind=0) :
    Encoding (SignedSource kind es k) :=
  DeletionConstantCNF.accept
    ⟨DeletionConstantCNF.blank,empty_hits kind es empty,by
      simpa only [DeletionConstantCNF.blank_count,Int.ofNat_zero] using nonnegative⟩
    (fun _ => Subtype.ext (funext fun i => by have live := i.isLt; omega))

structure CliqueView {n : Nat} (edges : Edges n) where
  blocks : Nat
  owner : Fin n → Fin blocks
  fits : blocks ≤ n
  complete : cliques edges owner

def cliqueCheck {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) : Bool :=
  (List.finRange n).all fun u => (List.finRange n).all fun v =>
    decide (u ≠ v → owner u = owner v → adjacent edges u v)

theorem clique_check_iff {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) :
    cliqueCheck edges owner = true ↔ cliques edges owner := by
  simp only [cliqueCheck,cliques,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]

def checkedPartition {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) : Option (CliqueView edges) :=
  if fits : q ≤ n then
    if legal : cliqueCheck edges owner = true then
      some ⟨q,owner,fits,(clique_check_iff edges owner).mp legal⟩
    else none
  else none

/-- The source codec certifies the view at this particular threshold.
    This permits protected fan and port views whose validity depends on it. -/
structure CoverView (W : Type) (s k : Nat) where
  order : Nat
  edges : Edges order
  core : Fin order → Fin s
  injective : Function.Injective core
  words : WitnessEquiv W (DeletionCoverSlots.Raw edges core k)
  partition : Option (CliqueView edges)

inductive Branch where
  | negative | empty | zero | belowFloor | tightTable | tightClauses | slackCover
  | budgetOnly | cycles | reachability
  deriving DecidableEq

structure Selection (W : Type) (narrow : Bool) where
  branch : Branch
  candidate : Candidate W (target narrow)

def fromEncoding {W : Type} (narrow : Bool) (out : Encoding W) : Candidate W (target narrow) :=
  match narrow with
  | false => ⟨out.flat,out.flatWitnesses⟩
  | true => ⟨out.narrow,out.narrowWitnesses⟩

def shiftSource {W V : Type} {narrow : Bool} (map : WitnessEquiv W V)
    (picked : Selection V narrow) : Selection W narrow :=
  ⟨picked.branch,⟨picked.candidate.output,map.trans picked.candidate.witnesses⟩⟩

def slack {W : Type} {s k : Nat} (view : CoverView W s k) (request : BudgetRequest)
    (narrow : Bool) : Selection W narrow :=
  let flat := DeletionBudgetSelection.choose s k false request
  let small := DeletionBudgetSelection.choose s k true request
  ⟨.slackCover,fromEncoding narrow
    (DeletionSlackCNF.compile view.edges view.core k view.words flat small)⟩

def coverDispatch {W : Type} {s k : Nat} (view : CoverView W s k)
    (request : BudgetRequest) (narrow : Bool) : Selection W narrow :=
  match view.partition with
  | none => slack view request narrow
  | some cl =>
    let floor := view.order-cl.blocks
    if low : k<floor then
      ⟨.belowFloor,fromEncoding narrow
        (DeletionConstantCNF.belowFloor view.edges view.core view.injective k cl.owner cl.complete low view.words)⟩
    else if tight : k=floor then
      let raw : WitnessEquiv W (DeletionCoverSlots.Raw view.edges view.core floor) := by
        rw [← tight]
        exact view.words
      let projected := raw.trans (DeletionCoverSlots.tight view.edges view.core view.injective cl.owner cl.complete)
      let start := projected.trans (TightCoverCNF.witnesses view.edges cl.owner cl.complete cl.fits)
      let output := DeletionCoverDispatch.tight view.edges cl.owner cl.complete start
      ⟨if output.table then .tightTable else .tightClauses,fromEncoding narrow output⟩
    else slack view request narrow

def fallback {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es) (k : Nat)
    (budget : BudgetRequest) (graph : GraphRequest) (narrow good : Bool)
    (law : good=true ↔ HitsCycles kind es DeletionConstantCNF.blank) :
    Selection (Source kind es k) narrow :=
  let plan := DeletionFallbackCNF.compile kind es shape k budget graph narrow good law
  let branch := match plan.graph with
    | none => .budgetOnly
    | some .cycles => .cycles
    | some .reachability => .reachability
  ⟨branch,plan.candidate⟩

/-- The signed guards precede graph and budget selection. A checked cover
    supplies a separate exact implementation of the ordinary raw relation. -/
def compile {n : Nat} (kind : Kind) (es : Edges n) (shape : Clean kind es) (k : Int)
    (view : Unit → Option (CoverView (Source kind es k.toNat) (slots n es.length kind) k.toNat))
    (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    Selection (SignedSource kind es k) narrow :=
  if low : k < 0 then
    ⟨.negative,fromEncoding narrow (DeletionConstantCNF.negative _ k low)⟩
  else if empty : slots n es.length kind = 0 then
    ⟨.empty,fromEncoding narrow (emptyEncoding kind es k (by omega) empty)⟩
  else
    let good := DeletionFallbackCNF.noCut kind es
    let law := DeletionFallbackCNF.no_cut_iff kind es shape
    if zero : k = 0 then by
      subst k
      exact ⟨.zero,fromEncoding narrow (DeletionConstantCNF.zero _ good law)⟩
    else
      let plan := match (if good then none else view ()) with
        | some check => coverDispatch check budget narrow
        | none => fallback kind es shape k.toNat budget graph narrow good law
      shiftSource (naturalize kind es k (by omega)) plan

def bidirected {n : Nat} (es : Edges n) (shape : Clean .directedVertex es)
    (checked : DeletionBidirectedView.checked es=true) (k : Nat)
    (part : Option (CliqueView (DeletionBidirectedView.base es))) :
    CoverView (Source .directedVertex es k) n k :=
  let raw := (WitnessEquiv.refl (Fin n → Bool)).restrict _ _
    (fun w => and_comm.trans
      (and_congr (DeletionDirectedCycleBridge.vertex es shape.loopless w) Int.ofNat_le.symm))
  ⟨n,DeletionBidirectedView.base es,id,fun _ _ h => h,
    raw.trans (DeletionSlackCNF.bidirectedView es checked k),part⟩

def reciprocal {n : Nat} (es : Edges n) (shape : Clean .directedVertex es) (k : Nat)
    (part : Option (CliqueView (DeletionBidirectedView.base es))) :
    Option (CoverView (Source .directedVertex es k) n k) :=
  if checked : DeletionBidirectedView.checked es=true then
    some (bidirected es shape checked k part)
  else none

theorem reciprocal_recognizes {n : Nat} (es : Edges n) (shape : Clean .directedVertex es) (k : Nat)
    (part : Option (CliqueView (DeletionBidirectedView.base es))) :
    (reciprocal es shape k part).isSome = true ↔
      ∀ e∈es, e.1≠e.2 ∧ (e.2,e.1)∈es := by
  rw [← DeletionBidirectedView.checked_iff]
  by_cases valid : DeletionBidirectedView.checked es=true <;> simp [reciprocal,valid]

end NPFormal.DeletionSignedCNF
