import TourCNF
import CycleFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CompactTourCNF
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open PermutationMatrix (pairs)
open TourEdgeWitnesses (Bits Valid adj)
open WalkComponents (Connected)

def width (g : WeightedTours.Instance) : Nat :=
  BinaryWidths.width (SortedTourMask.maxMass g.n g.weightBits)

theorem width_le_registered (g : WeightedTours.Instance) (live : 3≤g.n) :
    width g≤TourArithmetic.width g := by
  have enough := TourArithmetic.max_fits g live
  have positive : 0<TourArithmetic.width g := by
    change 0<g.weightBits+BinaryWidths.width (g.n-1)
    have := g.weightBitsPositive
    omega
  exact BinaryWidths.minimum _ _ positive enough

def topology (n : Nat) (live : 3≤n) (narrow : Bool) : TourFrontierCircuit.Result n :=
  let d := TourCNF.degrees n narrow
  if 6≤n then TourFrontierCircuit.append d.script d.zero (HamiltonianMatrix.zero n (by omega)) narrow (n/2)
  else d

theorem topology_on (n : Nat) (live : 3≤n) (narrow : Bool) (uses : 6≤n) :
    topology n live narrow=TourFrontierCircuit.append (TourCNF.degrees n narrow).script
      (TourCNF.degrees n narrow).zero (HamiltonianMatrix.zero n (by omega)) narrow (n/2) :=
  ite_eq_left uses

theorem topology_off (n : Nat) (live : 3≤n) (narrow : Bool) (skip : ¬6≤n) :
    topology n live narrow=TourCNF.degrees n narrow := ite_eq_right skip

theorem topology_valid {n : Nat} (live : 3≤n) (narrow : Bool) (bits : Bits n) :
    let d := topology n live narrow
    d.zero.eval (Program.eval (program d.script) bits)=false ∧
      (valid d.script bits=true ↔ (∀ u,DegreeTwoWeights.degree (adj bits) u=2) ∧
        ∀ v,Connected (adj bits) (HamiltonianMatrix.zero n (by omega)) v) := by
  let root := HamiltonianMatrix.zero n (by omega)
  change (topology n live narrow).zero.eval (Program.eval (program (topology n live narrow).script) bits)=false ∧ _
  by_cases uses : 6≤n
  · rw [topology_on n live narrow uses]
    let d := TourCNF.degrees n narrow
    have base := TourCNF.degrees_valid narrow bits
    have compiled := TourFrontierCircuit.append_values d.script d.zero root narrow (n/2) bits base.1
    refine ⟨compiled.1,compiled.2.trans ?_⟩
    rw [base.2]
    apply and_congr_right
    intro two
    let g : DegreeTwoWalk.Graph n := ⟨adj bits,TourEdgeWitnesses.symmetric bits,TourEdgeWitnesses.loopless bits,two⟩
    exact (CycleFrontier.sharp live g root (n/2)).trans
      ⟨And.left,fun h => ⟨h,Nat.le_refl _⟩⟩
  · rw [topology_off n live narrow uses]
    have existing := TourCNF.topology_valid live narrow bits
    change (TourCNF.topology n live narrow).zero.eval (Program.eval (program (TourCNF.topology n live narrow).script) bits)=false ∧ _ at existing
    rw [TourCNF.topology_off n live narrow uses] at existing
    exact existing

def arith (g : WeightedTours.Instance) (s : TourFrontierCircuit.Result g.n) : Σ m, Script (pairs g.n).length m :=
  if g.budget<SortedTourMask.maxMass g.n g.weightBits then
    let c := WeightedRows.compile (width g) (TourArithmetic.terms g s.script s.zero) s.zero g.budget
    ⟨c.dimension,concat s.script c.script⟩
  else ⟨s.dim,s.script⟩

theorem arith_on (g : WeightedTours.Instance) (s : TourFrontierCircuit.Result g.n)
    (active : g.budget<SortedTourMask.maxMass g.n g.weightBits) :
    arith g s=⟨_,concat s.script (WeightedRows.compile (width g)
      (TourArithmetic.terms g s.script s.zero) s.zero g.budget).script⟩ :=
  ite_eq_left active

theorem arith_off (g : WeightedTours.Instance) (s : TourFrontierCircuit.Result g.n)
    (inactive : ¬g.budget<SortedTourMask.maxMass g.n g.weightBits) : arith g s=⟨s.dim,s.script⟩ :=
  ite_eq_right inactive

theorem arith_valid (g : WeightedTours.Instance) (s : TourFrontierCircuit.Result g.n) (bits : Bits g.n)
    (rail : s.zero.eval (Program.eval (program s.script) bits)=false)
    (degree : valid s.script bits=true → ∀ u,DegreeTwoWeights.degree (adj bits) u=2) :
    valid (arith g s).2 bits=true ↔ valid s.script bits=true ∧ DegreeTwoWeights.edgeCost g (adj bits)≤g.budget := by
  by_cases active : g.budget<SortedTourMask.maxMass g.n g.weightBits
  · let c := WeightedRows.compile (width g) (TourArithmetic.terms g s.script s.zero) s.zero g.budget
    rw [arith_on g s active]
    change valid (concat s.script c.script) bits=true ↔ _
    rw [concat_valid,Bool.and_eq_true]
    have budgetFit := Nat.lt_trans active (BinaryWidths.fits (SortedTourMask.maxMass g.n g.weightBits))
    have modular := WeightedRows.modular_valid (width g) (TourArithmetic.terms g s.script s.zero) s.zero
      g.budget budgetFit (Program.eval (program s.script) bits) rail
    change valid c.script (Program.eval (program s.script) bits)=_ at modular
    rw [modular,TourArithmetic.total g s.script s.zero bits rail]
    apply and_congr_right
    intro good
    have fits : DegreeTwoWeights.edgeCost g (adj bits)<2^width g :=
      DegreeTwoWeights.word_fits g (adj bits) (TourEdgeWitnesses.symmetric bits) (degree good)
    rw [Nat.mod_eq_of_lt fits]
    exact Iff.of_eq decide_eq_true_eq
  · rw [arith_off g s active]
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    exact Nat.le_trans (DegreeTwoWeights.cost_bound g (adj bits) (TourEdgeWitnesses.symmetric bits) (degree h))
      (Nat.le_of_not_gt active)

def live (g : WeightedTours.Instance) (large : 3≤g.n) (narrow : Bool) : Σ m, Script (pairs g.n).length m :=
  arith g (topology g.n large narrow)

theorem live_valid (g : WeightedTours.Instance) (large : 3≤g.n) (narrow : Bool) (bits : Bits g.n) :
    valid (live g large narrow).2 bits=true ↔ Valid g bits := by
  let s := topology g.n large narrow
  have boundary := topology_valid large narrow bits
  change valid (arith g s).2 bits=true ↔ _
  rw [arith_valid g s bits boundary.1 (fun h => (boundary.2.mp h).1),boundary.2]
  exact ⟨fun h => ⟨large,h.1.1,h.1.2,h.2⟩, fun h => ⟨⟨h.degrees,h.connected⟩,h.budget⟩⟩

theorem live_bounded (g : WeightedTours.Instance) (large : 3≤g.n) : Bounded (live g large true).2 3 := by
  let s := topology g.n large true
  have seed := TourClauseWidths.degree (n:=g.n) (TourCNF.seedScript g.n) (TourClauseWidths.seed (pairs g.n).length)
  have geometry : Bounded s.script 3 := by
    change Bounded (topology g.n large true).script 3
    by_cases uses : 6≤g.n
    · rw [topology_on g.n large true uses]
      exact TourClauseWidths.frontier _ _ _ _ seed
    · rw [topology_off g.n large true uses]
      exact seed
  change Bounded (arith g s).2 3
  by_cases active : g.budget<SortedTourMask.maxMass g.n g.weightBits
  · rw [arith_on g s active]
    exact concat_bounded _ _ 3 geometry (WeightedRows.bounded _ _ _ _)
  · rw [arith_off g s active]
    exact geometry

def active (g : WeightedTours.Instance) (large : 3≤g.n) (narrow : Bool) : TourCNF.Result g narrow := by
  let s := (live g large narrow).2
  let adjust := (WitnessEquiv.refl (Bits g.n)).restrict (Valid g) (fun bits => valid s bits=true)
    (fun bits => (live_valid g large narrow bits).symm)
  refine ⟨output s,(TourEdgeWitnesses.reduction.witnesses g).trans
    (adjust.trans (MemoizedPrograms.cachedWitnesses s)),?_⟩
  intro h row member
  subst narrow
  obtain ⟨clause,found,rfl⟩ := List.mem_map.mp member
  change (clause.map (fun l => (⟨l.var,l.positive⟩ : Literal (live g large true).1))).length≤3
  simpa only [List.length_map] using GuardedPrograms.width s 3 (live_bounded g large) clause found

/-- This reference attains both tightened component bounds while keeping
    the production degree layout and the rooted edge-set witness codec. -/
def compile (g : WeightedTours.Instance) (narrow : Bool) : TourCNF.Result g narrow :=
  if large : 3≤g.n then active g large narrow else TourCNF.dead g large narrow

def sat : ParsimoniousReduction WeightedTours.problem satProblem where
  map g := (compile g false).formula
  witnesses g := (compile g false).witnesses

def three : ParsimoniousReduction WeightedTours.problem NumericRoutes.threeSatProblem where
  map g := ⟨(compile g true).formula,(compile g true).width rfl⟩
  witnesses g := (compile g true).witnesses

end NPFormal.CompactTourCNF
