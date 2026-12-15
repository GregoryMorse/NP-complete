import SquareCut
import ContactGuards
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SquareMinimum
open ContactGuards SquarePlan
open SatCutCompiler (signed)
open WeightedCutExpansion (soft)

/-- Costs for disjoint private helper graphs. A competitor may change the
    topology of each guard independently, and may give up direct contacts. -/
def helpers (gs : List Guard) : Nat := (gs.map Guard.n).sum
def hard (gs : List Guard) : Nat := (gs.map size).sum

theorem charge (gs : List Guard) (v e : Nat)
    (bounds : ∀ g ∈ gs, v ≤ g.n ∧ e ≤ size g) :
    v*gs.length ≤ helpers gs ∧ e*gs.length ≤ hard gs := by
  induction gs with
  | nil => simp [helpers,hard]
  | cons g tail ih =>
    have head := bounds g (by simp)
    have rest := ih (fun x hx => bounds x (List.mem_cons_of_mem _ hx))
    simp [helpers,hard,Nat.mul_add] at rest ⊢
    omega

/-- A relaxation of sign-correct expansion. We even allow the competitor to
    pick either sign per guard, subject only to the aggregate direct budget. -/
structure Bank (p : SignedCut.Instance) where
  free : Nat
  gs : List Guard
  cap : free ≤ (direct p.edges).length
  units : soft p = free + gs.length
  safe : ∀ g ∈ gs, ∃ neg, strict g neg

def Bank.vertices {p : SignedCut.Instance} (b : Bank p) : Nat := p.n + b.gs.length + helpers b.gs
def Bank.edges {p : SignedCut.Instance} (b : Bank p) : Nat := b.free + b.gs.length + hard b.gs

theorem minimum (p : SignedCut.Instance) (b : Bank p) :
    (output p).n ≤ b.vertices ∧ (output p).edges.length ≤ b.edges := by
  have limits := charge b.gs 2 4 (by
    intro g hg
    obtain ⟨neg,h⟩ := b.safe g hg
    obtain ⟨x,ok⟩ := h false
    exact ContactGuards.minimum _ _ _ x ok)
  have prices := dimensions p
  have units := b.units
  have cap := b.cap
  have sum := balance p
  unfold Bank.vertices Bank.edges
  omega

def squares (p : SignedCut.Instance) : Bank p where
  free := (direct p.edges).length
  gs := (contacts p.edges).map fun j => squareGuard j.2
  cap := Nat.le_refl _
  units := by rw [List.length_map,balance]
  safe := by
    intro g hg
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    exact ⟨j.2,(attained j.2).1⟩

theorem sharp (p : SignedCut.Instance) :
    (output p).n = (squares p).vertices ∧ (output p).edges.length = (squares p).edges := by
  have price (js : List (Contact p.n)) :
      helpers (js.map fun j => squareGuard j.2) = 2*js.length ∧
      hard (js.map fun j => squareGuard j.2) = 4*js.length := by
    induction js with
    | nil => simp [helpers,hard]
    | cons j tail ih =>
      have h := (attained j.2).2
      simp only [List.map_cons,helpers,hard,List.sum_cons,List.length_cons,h.1,h.2] at ih ⊢
      omega
  have dims := dimensions p
  have rows := price (contacts p.edges)
  simp only [Bank.vertices,Bank.edges,squares,List.length_map]
  omega

/-- A unit constraint has no adverse external contact. With the anchor
    fixed to false, the required bit need only win by one. -/
def pin (g : Guard) (bit : Bool) : Prop :=
  ∃ x, ∀ y, score g false (!bit) y < score g false bit x

theorem pinned (g : Guard) (bit : Bool) (h : pin g bit) :
    (!bit).toNat ≤ g.n ∧ 1 + (!bit).toNat ≤ size g := by
  obtain ⟨x,ok⟩ := h
  have l := ok (fun i => !(x i))
  rw [← ContactGuards.flip] at l
  have r := ok x
  have left : taps g.left false x ≤ g.left.length := List.countP_le_length
  have right : taps g.right bit x ≤ g.right.length := List.countP_le_length
  have cap : g.left.length ≤ g.n := by
    simpa using g.leftSimple.length_le_of_subset
      (show g.left ⊆ List.finRange g.n from fun i _ => List.mem_finRange i)
  unfold score at l r
  unfold size
  cases bit <;> simp at l r ⊢ <;> omega

/-- The compiler uses a single direct edge for a positive unit and a
    private path of length two for a negative unit. -/
structure Pins (p : CNF) where
  pos : List Guard
  neg : List Guard
  positives : pos.length = (SatCutUnits.indices p true).length
  negatives : neg.length = (SatCutUnits.indices p false).length
  high : ∀ g ∈ pos, pin g true
  low : ∀ g ∈ neg, pin g false

theorem unit_minimum (p : CNF) (b : Pins p) :
    (SatCutUnits.output p).n ≤ p.n+1+helpers b.pos+helpers b.neg ∧
    (SatCutUnits.output p).edges.length ≤ hard b.pos+hard b.neg := by
  have pos := charge b.pos 0 1 (fun g hg => pinned _ _ (b.high g hg))
  have neg := charge b.neg 1 2 (fun g hg => pinned _ _ (b.low g hg))
  have dims := SatCutUnits.sizes p
  have a := b.positives
  have c := b.negatives
  omega

/-- The class follows the same branch and fixes the normalized coefficients
    in the general case. Contradictions can compete with any graph at all. -/
def Costs (p : CNF) (v m : Nat) : Prop :=
  if []∈p.clauses then True
  else if SatCutUnits.allUnits p then
    if SatCutUnits.conflict p then True
    else ∃ b : Pins p, v = p.n+1+helpers b.pos+helpers b.neg ∧ m = hard b.pos+hard b.neg
  else ∃ b : Bank (signed p), v = b.vertices ∧ m = b.edges

theorem optimum (p : CNF) (v m : Nat) (c : Costs p v m) :
    (SquareCut.output p).n ≤ v ∧ (SquareCut.output p).edges.length ≤ m := by
  by_cases empty : []∈p.clauses
  · rw [SquareCut.output,ite_eq_left empty]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  rw [SquareCut.output,ite_eq_right empty]
  rw [Costs,ite_eq_right empty] at c
  by_cases units : SatCutUnits.allUnits p=true
  · rw [ite_eq_left units] at c ⊢
    by_cases bad : SatCutUnits.conflict p=true
    · rw [ite_eq_left bad]
      exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    rw [ite_eq_right bad] at c ⊢
    obtain ⟨b,rfl,rfl⟩ := c
    exact unit_minimum p b
  rw [ite_eq_right units] at c ⊢
  obtain ⟨b,rfl,rfl⟩ := c
  exact minimum _ b

def pinGuard (bit : Bool) : Guard :=
  if bit then ⟨0,true,[],[],[],by decide,by decide,by simp,by decide⟩
  else ⟨1,false,[0],[0],[],by decide,by decide,by simp,by decide⟩

theorem pin_ok (bit : Bool) : pin (pinGuard bit) bit := by
  refine ⟨fun _ => true,fun y => ?_⟩
  cases bit
  · change Fin 1 → Bool at y
    cases h : y 0 <;> simp [score,pinGuard,taps,inner,h]
  · exact Nat.zero_lt_one

def singles (p : CNF) : Pins p where
  pos := List.replicate (SatCutUnits.indices p true).length (pinGuard true)
  neg := List.replicate (SatCutUnits.indices p false).length (pinGuard false)
  positives := List.length_replicate
  negatives := List.length_replicate
  high := fun _ hg => (List.mem_replicate.mp hg).2.symm ▸ pin_ok true
  low := fun _ hg => (List.mem_replicate.mp hg).2.symm ▸ pin_ok false

theorem feasible (p : CNF) : Costs p (SquareCut.output p).n (SquareCut.output p).edges.length := by
  rw [SquareCut.output]
  by_cases empty : []∈p.clauses
  · simp [Costs,empty]
  rw [ite_eq_right empty]
  by_cases units : SatCutUnits.allUnits p=true
  · rw [ite_eq_left units]
    by_cases bad : SatCutUnits.conflict p=true
    · simp [Costs,empty,units,bad]
    rw [ite_eq_right bad,Costs,ite_eq_right empty,ite_eq_left units,ite_eq_right bad]
    refine ⟨singles p,?_⟩
    have prices := SatCutUnits.sizes p
    have singles_cost (k : Nat) (bit : Bool) :
        helpers (List.replicate k (pinGuard bit)) = (!bit).toNat*k ∧
        hard (List.replicate k (pinGuard bit)) = (1+(!bit).toNat)*k := by
      induction k with
      | zero => simp [helpers,hard]
      | succ k ih =>
        cases bit <;> simp [helpers,hard,List.replicate_succ,pinGuard,size] at ih ⊢ <;> omega
    have hi := singles_cost (SatCutUnits.indices p true).length true
    have lo := singles_cost (SatCutUnits.indices p false).length false
    simp only [singles]
    simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] at hi lo
    omega
  rw [ite_eq_right units,Costs,ite_eq_right empty,ite_eq_right units]
  exact ⟨squares (signed p),sharp (signed p)⟩

end NPFormal.SquareMinimum
