import CliqueDegreeCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CliqueCapacity
open CliqueDegreeCounts (total degree)
open GraphComplements (edgeCount)
open SubsetCountBounds (models truth truth_iff)

abbrev pairs (a : Nat) := (PermutationMatrix.pairs a).length
def budget (a r : Nat) := pairs a+r

/-- Nontrivial cliques in an initial complete graph plus one partial vertex. -/
def capacity (a r : Nat) : Nat := 2^a+2^r-(a+2)

theorem room (a r : Nat) : a+2≤2^a+2^r := by
  have enough (b : Nat) : b+1≤2^b := by
    induction b with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have last := Nat.two_pow_pos r
  have first := enough a
  omega

theorem product_gap (a b : Nat) (x : 0<a) (y : 0<b) : a+b≤a*b+1 := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [Nat.succ_mul,Nat.mul_succ]
      omega

theorem power_gap (x y : Nat) : 2^x+2^y≤2^(x+y)+1 := by
  rw [Nat.pow_add]
  exact product_gap _ _ (Nat.two_pow_pos x) (Nat.two_pow_pos y)

theorem power_exchange {r d a : Nat} (rd : r≤d) (da : d≤a) :
    2^d+2^(a+r-d)≤2^a+2^r := by
  let x := d-r
  let y := a-d
  have h := Nat.mul_le_mul_left (2^r) (power_gap x y)
  rw [Nat.mul_add,← Nat.pow_add,← Nat.pow_add,Nat.mul_add,← Nat.pow_add,Nat.mul_one] at h
  rw [show r+x=d by omega,show r+y=a+r-d by omega,show r+(x+y)=a by omega] at h
  exact h

theorem degree_below {a r d : Nat} (radix : r<a) (fits : d*(d+1)≤2*budget a r) : d<a := by
  have twice : 2*pairs a=a*(a-1) := FinitePairCounts.pairs_double a
  have last : a*(a+1)=a*(a-1)+2*a := by
    cases a with
    | zero => rfl
    | succ a =>
      have h : (a+1)+1=(a+1-1)+2 := by omega
      rw [h,Nat.mul_add,Nat.mul_comm (a+1) 2]
  by_cases other : a≤d
  · have mul := Nat.mul_le_mul other (show a+1≤d+1 by omega)
    rw [last] at mul
    unfold budget at fits
    omega
  · omega

theorem budget_after {a r d : Nat} (radix : r<a) (below : d<a) :
    ∃ b s, s<b ∧ budget b s=budget a r-d ∧
      capacity b s+(2^d-1)≤capacity a r := by
  have old := room a r
  have pos := Nat.two_pow_pos d
  by_cases within : d≤r
  · refine ⟨a,r-d,by omega,by unfold budget; omega,?_⟩
    have floor := room a (r-d)
    have sum := power_gap (r-d) d
    rw [show r-d+d=r by omega] at sum
    unfold capacity
    omega
  · have ar : 0<a := by omega
    have adj : a-1+1=a := by omega
    have half : pairs a=pairs (a-1)+(a-1) := by
      conv => lhs; rw [← adj]
      exact FinitePairCounts.pairs_succ (a-1)
    have pow : 2^a=2^(a-1)*2 := by
      calc 2^a=2^(a-1+1) := congrArg (fun x : Nat => (2 : Nat)^x) adj.symm
        _=2^(a-1)*2 := Nat.pow_succ _ _
    refine ⟨a-1,a-1+r-d,by omega,by unfold budget; omega,?_⟩
    have floor := room (a-1) (a-1+r-d)
    have exchange := power_exchange (show r≤d by omega) (show d≤a-1 by omega)
    unfold capacity
    omega

theorem upper (g : SymmetricGraphs.Instance) (a r : Nat) (radix : r<a)
    (size : edgeCount g=budget a r) : total g≤capacity a r := by
  generalize eq : edgeCount g=m at size ⊢
  induction m using Nat.strongRecOn generalizing g a r with
  | ind m ih =>
    by_cases zero : m=0
    · have no : edgeCount g=0 := eq.trans zero
      rw [CliqueDegreeCounts.no_edges g no]
      exact Nat.zero_le _
    · obtain ⟨v,pos,_,fits⟩ := CliqueDegreeCounts.min_degree g (by omega)
      let d := degree g v
      have cut := CliqueDegreeCounts.detach_step g v
      have edge := CliqueDegreeCounts.edges_detach g v
      have test : d*(d+1)≤2*budget a r := by rw [← size,← eq]; exact fits
      obtain ⟨b,s,small,next,dominates⟩ := budget_after radix (degree_below radix test)
      have dEq : edgeCount (CliqueDegreeCounts.detach g v)=m-d := by omega
      have smaller : m-d<m := by omega
      have lower := ih (m-d) smaller (CliqueDegreeCounts.detach g v) b s small dEq
        ((congrArg (· - d) size).trans next.symm)
      exact Nat.le_trans cut (Nat.le_trans (Nat.add_le_add_right lower _) dominates)

theorem from_threshold (p : SubsetDuality.Instance) :
    models .clique p≤total p.graph+CliqueLowThreshold.smallMass p.graph.n p.bound := by
  rw [CliqueLowThreshold.count_decompose]
  apply Nat.add_le_add_right
  apply CountCubes.count_mono
  intro w yes
  have valid := (truth_iff .clique (CliqueLowThreshold.high p) w).mp yes
  have size : max p.bound 2≤(VertexSubsets.card w : Int) := valid.1
  exact (truth_iff .clique ⟨p.graph,2⟩ w).mpr ⟨Int.le_trans (Int.le_max_right _ _) size,valid.2⟩

theorem threshold_bound (p : SubsetDuality.Instance) (a r : Nat) (radix : r<a)
    (size : edgeCount p.graph=budget a r) :
    models .clique p≤capacity a r+CliqueLowThreshold.smallMass p.graph.n p.bound :=
  Nat.le_trans (from_threshold p) (Nat.add_le_add_right (upper p.graph a r radix size) _)

theorem order_floor (p : SubsetDuality.Instance) (a r targetCount : Nat) (radix : r<a)
    (size : edgeCount p.graph=budget a r) (enough : targetCount≤models .clique p) :
    targetCount-capacity a r-1≤p.graph.n := by
  have maxCount := threshold_bound p a r radix size
  have atoms : CliqueLowThreshold.smallMass p.graph.n p.bound≤p.graph.n+1 := by
    unfold CliqueLowThreshold.smallMass
    split
    · split <;> omega
    · omega
  omega

def coordinates : Nat → Nat × Nat
  | 0 => (1,0)
  | m+1 =>
    let (a,r) := coordinates m
    if r+1=a then (a+1,0) else (a,r+1)

theorem coordinates_valid (m : Nat) :
    (coordinates m).2<(coordinates m).1 ∧ budget (coordinates m).1 (coordinates m).2=m := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rcases state : coordinates m with ⟨a,r⟩
    rw [state] at ih
    change r<a ∧ budget a r=m at ih
    have next : coordinates (m+1)=(if r+1=a then (a+1,0) else (a,r+1)) := by
      simp [coordinates,state]
    rw [next]
    by_cases full : r+1=a
    · rw [ite_eq_left full]
      change 0<a+1 ∧ pairs (a+1)+0=m+1
      have inc : pairs (a+1)=pairs a+a := FinitePairCounts.pairs_succ a
      rw [inc]
      change r<a ∧ pairs a+r=m at ih
      omega
    · rw [ite_eq_right full]
      change r+1<a ∧ budget a (r+1)=m+1
      unfold budget at *
      omega

abbrev bound (m : Nat) := capacity (coordinates m).1 (coordinates m).2

theorem total_le_bound (g : SymmetricGraphs.Instance) : total g≤bound (edgeCount g) := by
  have fits := coordinates_valid (edgeCount g)
  exact upper g _ _ fits.1 fits.2.symm

theorem threshold_le_bound (p : SubsetDuality.Instance) :
    models .clique p≤bound (edgeCount p.graph)+CliqueLowThreshold.smallMass p.graph.n p.bound := by
  have fits := coordinates_valid (edgeCount p.graph)
  exact threshold_bound p _ _ fits.1 fits.2.symm

theorem threshold_order (p : SubsetDuality.Instance) (required : Nat) (live : required≤models .clique p) :
    required-bound (edgeCount p.graph)-1≤p.graph.n := by
  have fits := coordinates_valid (edgeCount p.graph)
  exact order_floor p _ _ required fits.1 fits.2.symm live

end NPFormal.CliqueCapacity
