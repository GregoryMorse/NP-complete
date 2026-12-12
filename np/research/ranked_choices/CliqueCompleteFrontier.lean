import CliqueColex
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CliqueCompleteFrontier
open GraphComplements (edgeCount)
open SubsetDuality (Instance)
open SubsetCountBounds (models)
open CliqueCapacity (bound budget capacity coordinates coordinates_valid pairs)
open RankedFifteenBounds (amount)
open SubsetEdgeFrontier (eligible exp)

attribute [local irreducible] SubsetCountBounds.models

theorem pairs_mono {a n : Nat} (fits : a≤n) : pairs a≤pairs n := by
  induction n with
  | zero =>
    have same : a=0 := by omega
    exact Nat.le_of_eq (congrArg pairs same)
  | succ n ih =>
    by_cases same : a=n+1
    · exact Nat.le_of_eq (congrArg pairs same)
    · have low := ih (by omega)
      have step : pairs (n+1)=pairs n+n := FinitePairCounts.pairs_succ n
      omega

theorem bound_next (m : Nat) : bound m<bound (m+1) := by
  rcases state : coordinates m with ⟨a,r⟩
  have fits := coordinates_valid m
  rw [state] at fits
  have radix : r<a := fits.1
  have next : coordinates (m+1)=(if r+1=a then (a+1,0) else (a,r+1)) := by
    simp [coordinates,state]
  unfold bound
  rw [state,next]
  by_cases full : r+1=a
  · simp only [ite_eq_left full,capacity,Nat.pow_zero]
    have left := CliqueCapacity.room a r
    have right := CliqueCapacity.room (a+1) 0
    have pow : (2 : Nat)^a=2^r*2 := by rw [← full,Nat.pow_succ]
    have powNext : (2 : Nat)^(a+1)=2^r*2*2 := by rw [Nat.pow_succ,pow]
    simp only [pow,powNext,Nat.pow_zero] at left right ⊢
    have positive := Nat.two_pow_pos r
    omega
  · simp only [ite_eq_right full,capacity,Nat.pow_succ _ r]
    have left := CliqueCapacity.room a r
    have positive := Nat.two_pow_pos r
    omega

theorem bound_strict {m n : Nat} (small : m<n) : bound m<bound n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases same : m=n
    · exact same ▸ bound_next n
    · exact Nat.lt_trans (ih (by omega)) (bound_next n)

def lastEdge (e : Nat) : Nat := pairs (e+4)

theorem coordinates_small {e m : Nat} (small : m<lastEdge e) :
    (coordinates m).1≤e+3 ∧ (coordinates m).2≤e+2 := by
  have fits := coordinates_valid m
  have low : (coordinates m).1≤e+3 := by
    by_cases high : e+4≤(coordinates m).1
    · have count := pairs_mono high
      unfold lastEdge at small
      unfold budget at fits
      omega
    · omega
  exact ⟨low,by omega⟩

theorem two_pow_linear (e : Nat) : e+1≤(2 : Nat)^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ]
    omega

theorem sparse_separation {e m : Nat} (small : m<lastEdge e) :
    e+4<amount e-bound m-1 := by
  have ⟨a,r⟩ := coordinates_small small
  have first := Nat.pow_le_pow_right (by decide : 1≤(2 : Nat)) a
  have extra := Nat.pow_le_pow_right (by decide : 1≤(2 : Nat)) r
  rw [Nat.pow_add] at first extra
  have radix := (coordinates_valid m).1
  have room := CliqueCapacity.room (coordinates m).1 (coordinates m).2
  have linear := two_pow_linear e
  unfold amount bound capacity
  omega

def sparse (e m : Nat) : Instance :=
  CliqueColex.padded (coordinates m).1 (coordinates m).2 (amount e-bound m-1)

theorem sparse_parameters {e m : Nat} (small : m<lastEdge e) :
    (sparse e m).graph.n=amount e-bound m-1 ∧ edgeCount (sparse e m).graph=m ∧
      models .clique (sparse e m)=amount e := by
  have fit := coordinates_valid m
  have core := CliqueColex.graph_order (coordinates m).1 (coordinates m).2
  have low := (coordinates_small small).1
  have size := sparse_separation small
  have enough : (CliqueColex.graph (coordinates m).1 (coordinates m).2).n+bound m+1≤amount e := by
    split at core <;> omega
  have params := CliqueColex.padded_fit _ _ (amount e) fit.1 enough
  simpa only [sparse,fit.2] using params

def order (e m : Nat) : Nat := if m<lastEdge e then amount e-bound m-1 else e+4

def target (b : Nat) (strict : Bool) (m : Nat) : Instance :=
  if m<lastEdge (exp b strict) then sparse (exp b strict) m else CliqueCoreFrontier.reference b strict

theorem reference_parameters {b k : Nat} {strict : Bool}
    (complete : RankedSubsetOrder.boundary (exp b strict)=some k) :
    (CliqueCoreFrontier.reference b strict).graph.n=exp b strict+4 ∧
      edgeCount (CliqueCoreFrontier.reference b strict).graph=lastEdge (exp b strict) ∧
      (CliqueCoreFrontier.reference b strict).bound=k := by
  unfold CliqueCoreFrontier.reference RankedSubsetOrder.target
  rw [complete]
  refine ⟨rfl,?_,rfl⟩
  let g := (RankedSubsetOrder.edgeless (exp b strict+4) k).graph
  change edgeCount (GraphComplements.complement g)=pairs g.n
  have partition := GraphComplements.edge_partition g
  have empty : edgeCount g=0 := by
    change ((PermutationMatrix.pairs g.n).filter (fun _ => false)).length=0
    simp
  have twice : 2*pairs g.n=g.n*(g.n-1) := FinitePairCounts.pairs_double g.n
  omega

theorem parameters {b k m : Nat} {strict : Bool}
    (complete : RankedSubsetOrder.boundary (exp b strict)=some k) (limit : m≤lastEdge (exp b strict)) :
    (target b strict m).graph.n=order (exp b strict) m ∧ edgeCount (target b strict m).graph=m ∧
      models .clique (target b strict m)=amount (exp b strict) := by
  unfold target order
  by_cases small : m<lastEdge (exp b strict)
  · simp only [ite_eq_left small]
    exact sparse_parameters small
  · simp only [ite_eq_right small]
    have params := reference_parameters complete
    have equal : m=lastEdge (exp b strict) := by omega
    exact ⟨params.1,params.2.1.trans equal.symm,RankedSubsetOrder.count_target _ _⟩

theorem decreasing {e m n : Nat} (small : m<n) (limit : n≤lastEdge e) : order e n<order e m := by
  have first : m<lastEdge e := by omega
  unfold order
  simp only [ite_eq_left first]
  by_cases second : n<lastEdge e
  · simp only [ite_eq_left second]
    have steps := bound_strict small
    have room := sparse_separation second
    omega
  · simpa only [ite_eq_right second] using sparse_separation first

theorem lower_order (p : Instance) {b : Nat} {strict : Bool}
    (good : eligible b strict (models .clique p)=true) :
    order (exp b strict) (edgeCount p.graph)≤p.graph.n := by
  have live := SubsetEdgeFrontier.eligible_floor good
  by_cases small : edgeCount p.graph<lastEdge (exp b strict)
  · simpa only [order,ite_eq_left small] using CliqueCapacity.threshold_order p _ live
  · simpa only [order,ite_eq_right small] using SubsetCountBounds.order_floor .clique p _ live

/-- This comparison applies even when no complete graph realizes the boundary count. -/
theorem order_rigidity (p : Instance) {b m : Nat} {strict : Bool}
    (limit : m≤lastEdge (exp b strict)) (good : eligible b strict (models .clique p)=true)
    (cost : edgeCount p.graph≤m) (size : p.graph.n≤order (exp b strict) m) :
    edgeCount p.graph=m ∧ p.graph.n=order (exp b strict) m := by
  have floor := lower_order p good
  have same : edgeCount p.graph=m := by
    by_cases smaller : edgeCount p.graph<m
    · have gap := decreasing smaller limit
      omega
    · omega
  rw [same] at floor
  exact ⟨same,by omega⟩

theorem sparse_optimal (p : Instance) {b m : Nat} {strict : Bool}
    (small : m<lastEdge (exp b strict)) (good : eligible b strict (models .clique p)=true)
    (cost : edgeCount p.graph≤edgeCount (sparse (exp b strict) m).graph)
    (size : p.graph.n≤(sparse (exp b strict) m).graph.n) :
    edgeCount p.graph=m ∧ p.graph.n=amount (exp b strict)-bound m-1 := by
  have params := sparse_parameters small
  rw [params.1] at size
  rw [params.2.1] at cost
  have fit : p.graph.n≤order (exp b strict) m := by simpa only [order,ite_eq_left small] using size
  simpa only [order,ite_eq_left small] using order_rigidity p (Nat.le_of_lt small) good cost fit

theorem sparse_fits {e m cap : Nat} (small : m<lastEdge e) :
    (sparse e m).graph.n≤cap ↔ amount e-cap-1≤bound m := by
  rw [(sparse_parameters small).1]
  omega

theorem sparse_suffix {e m n cap : Nat} (small : m<n) (limit : n<lastEdge e)
    (fits : (sparse e m).graph.n≤cap) : (sparse e n).graph.n≤cap :=
  (sparse_fits limit).mpr (Nat.le_trans ((sparse_fits (Nat.lt_trans small limit)).mp fits)
    (Nat.le_of_lt (bound_strict small)))

theorem complete_fifteen : RankedSubsetOrder.boundary 0=some 1 := by decide +kernel

theorem complete_one_twenty : RankedSubsetOrder.boundary 3=some 2 := by decide +kernel

theorem one_twenty_size : lastEdge 3=21 ∧ amount 3=120 := by decide +kernel

theorem dominates (p : Instance) {b k : Nat} {strict : Bool}
    (complete : RankedSubsetOrder.boundary (exp b strict)=some k)
    (good : eligible b strict (models .clique p)=true) :
    ∃ m≤lastEdge (exp b strict), edgeCount (target b strict m).graph≤edgeCount p.graph ∧
      (target b strict m).graph.n≤p.graph.n := by
  let e := exp b strict
  let m := min (edgeCount p.graph) (lastEdge e)
  have cap : m≤lastEdge e := Nat.min_le_right _ _
  have params := parameters complete cap
  refine ⟨m,cap,?_,?_⟩
  · rw [params.2.1]
    exact Nat.min_le_left _ _
  · have lower := lower_order p good
    rw [params.1]
    by_cases small : edgeCount p.graph<lastEdge e
    · rwa [show m=edgeCount p.graph from Nat.min_eq_left (by omega)]
    · have eq : m=lastEdge e := Nat.min_eq_right (by omega)
      rw [eq]
      change order e (lastEdge e)≤p.graph.n
      rw [order,ite_eq_right (Nat.lt_irrefl _)]
      exact SubsetCountBounds.order_floor .clique p e (SubsetEdgeFrontier.eligible_floor good)

theorem optimal (p : Instance) {b k m : Nat} {strict : Bool}
    (complete : RankedSubsetOrder.boundary (exp b strict)=some k) (limit : m≤lastEdge (exp b strict))
    (good : eligible b strict (models .clique p)=true)
    (cost : edgeCount p.graph≤edgeCount (target b strict m).graph)
    (size : p.graph.n≤(target b strict m).graph.n) :
    edgeCount p.graph=edgeCount (target b strict m).graph ∧ p.graph.n=(target b strict m).graph.n := by
  have params := parameters complete limit
  rw [params.1] at size ⊢
  rw [params.2.1] at cost ⊢
  exact order_rigidity p limit good cost size

def code (b : Nat) (strict : Bool) (m : Nat) :
    WitnessEquiv (Fin (amount (exp b strict))) (Solutions (SubsetDuality.problem .clique) (target b strict m)) := by
  unfold target
  split
  · next small =>
    let m0 := amount (exp b strict)-bound m-1
    let g := CliqueColex.graph (coordinates m).1 (coordinates m).2
    have count := (sparse_parameters small).2.2
    change models .clique (CliquePadding.target g (m0-g.n) 0)=amount (exp b strict) at count
    exact ((CliqueIndexed.index g (m0-g.n) 0).trans (WitnessEquiv.finCast count)).symm
  · exact RankedSubsetOrder.code .clique (exp b strict)

def exact {P : Problem} (b m : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    ParsimoniousReduction P (SubsetDuality.problem .clique) where
  map p := target (b p) false (m p)
  witnesses p := (source p).trans (code (b p) false (m p))

def strict {P : Problem} (b m : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    UniformReduction P (SubsetDuality.problem .clique) where
  map p := target (b p) true (m p)
  factor _ := 2
  positive _ := by decide
  witnesses p := (((source p).product (WitnessEquiv.refl (Fin 2))).trans
    ((WitnessEquiv.finProduct _ _ (by decide)).trans
      ((WitnessEquiv.finCast (RankedFifteenFrontier.next_amount (b p)).symm).trans
        (code (b p) true (m p))))).symm

end NPFormal.CliqueCompleteFrontier
