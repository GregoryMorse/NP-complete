import CliquePadding
import SubsetEdgeFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CliqueCoreFrontier
open GraphComplements (edgeCount)
open SubsetDuality (Instance)
open SubsetCountBounds (models)
open RankedFifteenBounds (amount positive)
open SubsetEdgeFrontier (eligible eligible_iff allowed exp)

def leastDivisor (q floor : Nat) : Nat := max 2 ((floor-1)/q+1)

theorem least_strict (q floor : Nat) : 1<leastDivisor q floor := by
  have ge := Nat.le_max_left 2 ((floor-1)/q+1)
  unfold leastDivisor
  omega

theorem least_fits (q floor : Nat) (live : 0<q) : floor≤q*leastDivisor q floor := by
  by_cases zero : floor=0
  · simp [zero]
  · have eq := Nat.div_add_mod (floor-1) q
    have rem := Nat.mod_lt (floor-1) live
    have ge := Nat.mul_le_mul_left q (Nat.le_max_right 2 ((floor-1)/q+1))
    have total : q*((floor-1)/q+1)=q*((floor-1)/q)+q := by simp [Nat.mul_add]
    unfold leastDivisor
    omega

theorem least_minimal (q floor f : Nat) (live : 0<q) (strict : 1<f) (fits : floor≤q*f) :
    leastDivisor q floor≤f := by
  apply Nat.max_le.mpr
  refine ⟨by omega,?_⟩
  by_cases zero : floor=0
  · simp [zero]
    omega
  · have less : floor-1<f*q := by rw [Nat.mul_comm]; omega
    have d := (Nat.div_lt_iff_lt_mul live).mpr less
    omega

def constant (g : SymmetricGraphs.Instance) (empty : Bool) : Nat :=
  models .clique ⟨g,2⟩+empty.toNat

def useDivisor (q : Nat) (g : SymmetricGraphs.Instance) (empty strict : Bool) : Nat :=
  if strict then leastDivisor q (g.n+constant g empty) else 1

def low (q : Nat) (g : SymmetricGraphs.Instance) (empty strict : Bool) : Instance :=
  let free := q*useDivisor q g empty strict-constant g empty-g.n
  CliquePadding.target g free (if empty then 0 else 1)

theorem low_order (q : Nat) (g : SymmetricGraphs.Instance) (empty strict : Bool)
    (fits : g.n+constant g empty≤q*useDivisor q g empty strict) :
    (low q g empty strict).graph.n=q*useDivisor q g empty strict-constant g empty := by
  change g.n+(q*useDivisor q g empty strict-constant g empty-g.n)=_
  omega

theorem low_edges (q : Nat) (g : SymmetricGraphs.Instance) (empty strict : Bool) :
    edgeCount (low q g empty strict).graph=edgeCount g := CliquePadding.edges_same _ _

theorem low_count (q : Nat) (g : SymmetricGraphs.Instance) (empty strict : Bool)
    (fits : g.n+constant g empty≤q*useDivisor q g empty strict) :
    models .clique (low q g empty strict)=q*useDivisor q g empty strict := by
  let free := q*useDivisor q g empty strict-constant g empty-g.n
  have eq := CliquePadding.count_formula g free (if empty then 0 else 1)
  have a : max (if empty then 0 else 1 : Int) 2=2 := by cases empty <;> decide
  rw [a] at eq
  have plain : CliqueLowThreshold.smallMass (g.n+free) (if empty then 0 else 1)=g.n+free+empty.toNat := by
    cases empty <;> simp [CliqueLowThreshold.smallMass]
  rw [plain] at eq
  change models .clique (low q g empty strict)=_ at eq
  have offset : constant g empty=models .clique ⟨g,2⟩+empty.toNat := rfl
  dsimp only [free] at eq
  omega

inductive Layout where
  | high (graph : SymmetricGraphs.Instance) (k : Int)
  | padded (graph : SymmetricGraphs.Instance) (includeEmpty : Bool)

def base : Layout → SymmetricGraphs.Instance
  | .high g _ | .padded g _ => g

def target (q : Nat) (strict : Bool) : Layout → Instance
  | .high g k => ⟨g,k⟩
  | .padded g empty => low q g empty strict

theorem edges (q : Nat) (strict : Bool) (a : Layout) : edgeCount (target q strict a).graph=edgeCount (base a) := by
  cases a
  · rfl
  · exact low_edges _ _ _ _

theorem low_parameters (p : Instance) (lower : p.bound<2) :
    models .clique p=p.graph.n+constant (CliqueSupport.core p.graph) (decide (p.bound≤0)) := by
  rw [CliqueLowThreshold.core_formula]
  have remove : max p.bound 2=2 := Int.max_eq_right (by omega)
  have h : CliqueSupport.output (CliqueLowThreshold.high p)=⟨CliqueSupport.core p.graph,2⟩ := by
    unfold CliqueSupport.output CliqueLowThreshold.high
    simp only [remove]
  rw [h]
  simp only [constant,CliqueLowThreshold.smallMass,ite_eq_left (show p.bound≤1 by omega)]
  by_cases z : p.bound≤0 <;> simp [z] <;> omega

/-- Every eligible target has a weakly smaller representative using only its
edge endpoints, with optimal isolate padding at threshold zero or one. -/
theorem spanning (p : Instance) (b : Nat) (strict : Bool)
    (good : eligible b strict (models .clique p)=true) :
    ∃ a : Layout, (base a).n≤2*edgeCount p.graph ∧
      (target (amount b) strict a).graph.n≤p.graph.n ∧
      edgeCount (target (amount b) strict a).graph=edgeCount p.graph ∧
      eligible b strict (models .clique (target (amount b) strict a))=true := by
  let g := CliqueSupport.core p.graph
  have sz := CliqueSupport.order_bound p.graph
  have same := CliqueSupport.edges_same p.graph
  by_cases large : 2≤p.bound
  · let a := Layout.high g p.bound
    have eq := CliqueSupport.large_count p large
    exact ⟨a,sz.2,sz.1,same,by change eligible b strict (models .clique (CliqueSupport.output p))=true; rw [← eq]; exact good⟩
  · obtain ⟨d,admissible,equal⟩ := (eligible_iff _ _ _).mp good
    let e := decide (p.bound≤0)
    let a := Layout.padded g e
    let f := useDivisor (amount b) g e strict
    have value : p.graph.n+constant g e=amount b*d := (low_parameters p (by omega)).symm.trans equal
    have baseOrder : g.n≤p.graph.n := sz.1
    have fits : g.n+constant g e≤amount b*f := by
      cases strict
      · have d1 : d=1 := eq_of_beq admissible
        have f1 : f=1 := rfl
        rw [f1,← d1,← value]
        omega
      · exact least_fits _ _ (positive b)
    have factor_min : f≤d := by
      cases strict
      · exact Nat.le_of_eq (eq_of_beq admissible).symm
      · exact least_minimal _ _ _ (positive b) (of_decide_eq_true admissible)
          (by rw [← value]; omega)
    have permittedFactor : allowed strict f=true := by
      cases strict
      · rfl
      · exact decide_eq_true (least_strict _ _)
    have count_eq : models .clique (target (amount b) strict a)=amount b*f := low_count _ _ _ _ fits
    have order_eq : (target (amount b) strict a).graph.n=amount b*f-constant g e :=
      low_order _ _ _ _ fits
    have count_bound := Nat.mul_le_mul_left (amount b) factor_min
    exact ⟨a,sz.2,by omega,(edges _ _ a).trans same,
      (eligible_iff _ _ _).mpr ⟨f,permittedFactor,count_eq⟩⟩

def reference (b : Nat) (strict : Bool) : Instance := RankedSubsetOrder.target .clique (exp b strict)

theorem reference_count (b : Nat) (strict : Bool) :
    eligible b strict (models .clique (reference b strict))=true := by
  rw [reference,RankedSubsetOrder.count_target]
  exact SubsetEdgeFrontier.baseline_eligible b strict

theorem reference_order (p : Instance) (b : Nat) (strict : Bool)
    (good : eligible b strict (models .clique p)=true) : (reference b strict).graph.n≤p.graph.n := by
  obtain ⟨d,admissible,equal⟩ := (eligible_iff _ _ _).mp good
  cases strict
  · have one : d=1 := eq_of_beq admissible
    exact RankedSubsetOrder.exact_order_minimum .clique b p (by simpa [one] using equal)
  · exact RankedSubsetOrder.strict_order_minimum .clique b d (of_decide_eq_true admissible) p equal

theorem edgeless_count (n : Nat) :
    models .clique (CliquePadding.target (RankedSubsetOrder.edgeless 0 0).graph n 0)=n+1 := by
  have eq := CliquePadding.count_formula (RankedSubsetOrder.edgeless 0 0).graph n 0
  have zero : models .clique ⟨(RankedSubsetOrder.edgeless 0 0).graph,2⟩=0 := by decide +kernel
  simpa only [show max (0 : Int) 2=2 by decide,zero,Nat.zero_add,CliqueLowThreshold.smallMass,
    show (RankedSubsetOrder.edgeless 0 0).graph.n=0 by rfl,
    show (0 : Int)≤1 by decide,show (0 : Int)≤0 by decide,ite_true] using eq

theorem finite_vertex_cutoff (b : Nat) (strict : Bool) :
    ∃ p : Instance, p.graph.n=amount (exp b strict)-1 ∧ edgeCount p.graph=0 ∧
      eligible b strict (models .clique p)=true := by
  let n := amount (exp b strict)-1
  let g := (RankedSubsetOrder.edgeless 0 0).graph
  have c := edgeless_count n
  have positiveAmount := positive (exp b strict)
  have eq : n+1=amount (exp b strict) := by dsimp [n]; omega
  refine ⟨CliquePadding.target g n 0,Nat.zero_add _,CliquePadding.edges_same g n,?_⟩
  rw [c,eq]
  exact SubsetEdgeFrontier.baseline_eligible b strict

theorem base_order (q : Nat) (strict : Bool) (a : Layout) : (base a).n≤(target q strict a).graph.n := by
  cases a
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _

def cutoff (b : Nat) (strict : Bool) : Nat := amount (exp b strict)-1

/-- Every target is dominated by the minimum-order reference, or by a
candidate whose core fits the edge budget and whose order fits the isolate cutoff. -/
theorem comparison_envelope (p : Instance) (b : Nat) (strict : Bool)
    (good : eligible b strict (models .clique p)=true) :
    ∃ r : Instance, r.graph.n≤p.graph.n ∧ edgeCount r.graph≤edgeCount p.graph ∧
      eligible b strict (models .clique r)=true ∧ r.graph.n≤cutoff b strict ∧
      (r=reference b strict ∨ edgeCount r.graph=0 ∨
        ∃ a : Layout, r=target (amount b) strict a ∧
          (base a).n≤min r.graph.n (2*edgeCount r.graph) ∧
          edgeCount r.graph<edgeCount (reference b strict).graph) := by
  obtain ⟨zero,size,none,valid⟩ := finite_vertex_cutoff b strict
  have zeroFits : zero.graph.n=cutoff b strict := size
  by_cases large : cutoff b strict≤p.graph.n
  · exact ⟨zero,by omega,by omega,valid,Nat.le_of_eq zeroFits,Or.inr (Or.inl none)⟩
  · by_cases dense : edgeCount (reference b strict).graph≤edgeCount p.graph
    · have fits := reference_order p b strict good
      exact ⟨reference b strict,fits,dense,reference_count b strict,by omega,Or.inl rfl⟩
    · obtain ⟨a,coreFit,small,same,admissible⟩ := spanning p b strict good
      have note := base_order (amount b) strict a
      have fewer : edgeCount (target (amount b) strict a).graph<edgeCount (reference b strict).graph := by omega
      exact ⟨target (amount b) strict a,small,Nat.le_of_eq same,admissible,by omega,Or.inr (Or.inr
        ⟨a,rfl,Nat.le_min.mpr ⟨note,by omega⟩,fewer⟩)⟩

end NPFormal.CliqueCoreFrontier
