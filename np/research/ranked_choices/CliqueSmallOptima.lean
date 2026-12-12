import CliqueSetBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.CliqueSmallOptima
open GraphComplements (edgeCount)
open SubsetDuality (Instance)
open SubsetCountBounds (models)
open CliqueCapacity (bound)
open CliqueDegreeCounts (total degree detach)
open CliqueSetBounds (HasClique)

theorem edge_loss (g : SymmetricGraphs.Instance) (v : Fin g.n) (m : Nat) (size : edgeCount g=m) :
    edgeCount (detach g v)=m-degree g v := by
  have lowered := CliqueDegreeCounts.edges_detach g v
  omega

theorem first_exception (g : SymmetricGraphs.Instance) (k m upper : Nat) (size : edgeCount g=m)
    (large : 2≤k) (positive : 0<m) (fit : 2*m<(k-1)*(k+1)) (absent : ¬HasClique g k)
    (step : ∀ d : Fin k, 0<d.val → d.val≤k-2 → bound (m-d.val)+(2^d.val-1)≤upper) :
    total g≤upper := by
  rcases CliqueSetBounds.small_degree_or_clique g k large (by omega) (by rwa [size]) with some | bad
  · obtain ⟨v,pos,small⟩ := some
    have cut := CliqueDegreeCounts.detach_step g v
    have boundNext := CliqueCapacity.total_le_bound (detach g v)
    rw [edge_loss g v m size] at boundNext
    have next := step ⟨degree g v,by omega⟩ pos small
    exact Nat.le_trans cut (Nat.le_trans (Nat.add_le_add_right boundNext _) next)
  · exact (absent bad).elim

theorem without_five_ten (g : SymmetricGraphs.Instance) (size : edgeCount g=10)
    (absent : ¬HasClique g 5) : total g≤19 :=
  first_exception g 5 10 19 size (by decide) (by decide) (by decide) absent (by decide +kernel)

theorem without_six_fifteen (g : SymmetricGraphs.Instance) (size : edgeCount g=15)
    (absent : ¬HasClique g 6) : total g≤42 :=
  first_exception g 6 15 42 size (by decide) (by decide) (by decide) absent (by decide +kernel)

theorem next_exception (g : SymmetricGraphs.Instance) (k m previous upper : Nat)
    (size : edgeCount g=m) (large : 2≤k) (positive : 0<m)
    (fit : 2*m<(k-1)*(k+1)) (absent : ¬HasClique g k)
    (first : ∀ h : SymmetricGraphs.Instance,edgeCount h=m-1 → ¬HasClique h k → total h≤previous)
    (one : previous+1≤upper)
    (step : ∀ d : Fin k, 2≤d.val → d.val≤k-2 → bound (m-d.val)+(2^d.val-1)≤upper) :
    total g≤upper := by
  rcases CliqueSetBounds.small_degree_or_clique g k large (by omega) (by rwa [size]) with some | bad
  · obtain ⟨v,pos,small⟩ := some
    have cut := CliqueDegreeCounts.detach_step g v
    have es := edge_loss g v m size
    by_cases single : degree g v=1
    · have low := first (detach g v) (by omega) (CliqueSetBounds.detach_preserves_absence g v k absent)
      simp only [single,show (2 : Nat)^1-1=1 by decide] at cut
      omega
    · have boundNext := CliqueCapacity.total_le_bound (detach g v)
      rw [es] at boundNext
      have two : 2≤degree g v := by omega
      have next := step ⟨degree g v,by omega⟩ two small
      exact Nat.le_trans cut (Nat.le_trans (Nat.add_le_add_right boundNext _) next)
  · exact (absent bad).elim

theorem without_five_eleven (g : SymmetricGraphs.Instance) (size : edgeCount g=11)
    (absent : ¬HasClique g 5) : total g≤21 :=
  next_exception g 5 11 19 21 size (by decide) (by decide) (by decide) absent
    without_five_ten (by decide) (by decide +kernel)

theorem without_six_sixteen (g : SymmetricGraphs.Instance) (size : edgeCount g=16)
    (absent : ¬HasClique g 6) : total g≤44 :=
  next_exception g 6 16 42 44 size (by decide) (by decide) (by decide) absent
    without_six_fifteen (by decide) (by decide +kernel)

theorem model_ub (p : Instance) : models .clique p≤total p.graph+p.graph.n+1 := by
  have bound := CliqueCapacity.from_threshold p
  unfold CliqueLowThreshold.smallMass at bound
  split at bound
  · split at bound <;> omega
  · omega

theorem low_count_lb (p : Instance) (low : p.bound<2) : total p.graph+p.graph.n≤models .clique p := by
  have sum := CliqueLowThreshold.count_decompose p
  have lift : CliqueLowThreshold.high p=⟨p.graph,2⟩ := by
    unfold CliqueLowThreshold.high
    rw [Int.max_eq_right (by omega : p.bound≤2)]
  rw [lift] at sum
  simp only [CliqueLowThreshold.smallMass,ite_eq_left (show p.bound≤1 by omega)] at sum
  change models .clique p=total p.graph+(p.graph.n+(if p.bound≤0 then 1 else 0)) at sum
  omega

theorem high_count_ub (p : Instance) (high : 2≤p.bound) : models .clique p≤total p.graph := by
  have bound := CliqueCapacity.from_threshold p
  simp only [CliqueLowThreshold.smallMass,ite_eq_right (show ¬p.bound≤1 by omega),Nat.add_zero] at bound
  exact bound

theorem minimum_order_fifteen (p : Instance) (exactCount : models .clique p=15) : 4≤p.graph.n := by
  have eligible : SubsetEdgeFrontier.eligible 0 false (models .clique p)=true := by
    rw [exactCount]
    decide +kernel
  have lower := CliqueCoreFrontier.reference_order p 0 false eligible
  have size : (CliqueCoreFrontier.reference 0 false).graph.n=4 := by decide +kernel
  exact size ▸ lower

theorem minimum_order_thirty (p : Instance) (d : Nat) (strict : 1<d)
    (count : models .clique p=15*d) : 6≤p.graph.n := by
  have eligible : SubsetEdgeFrontier.eligible 0 true (models .clique p)=true :=
    (SubsetEdgeFrontier.eligible_iff _ _ _).mpr ⟨d,decide_eq_true strict,count⟩
  have lower := CliqueCoreFrontier.reference_order p 0 true eligible
  have size : (CliqueCoreFrontier.reference 0 true).graph.n=6 := by decide +kernel
  exact size ▸ lower

def exactFifteenOrder (m : Nat) : Nat := if m≤5 then 14-bound m else 4

theorem exact_fifteen (p : Instance) (count : models .clique p=15) :
    exactFifteenOrder (edgeCount p.graph)≤p.graph.n := by
  unfold exactFifteenOrder
  split
  · have lower := CliqueCapacity.threshold_order p 15 (by omega)
    omega
  · exact minimum_order_fifteen p count

theorem thirty_ten_eleven (p : Instance) (d m : Nat) (strict : 1<d)
    (count : models .clique p=15*d) (edges : edgeCount p.graph=m) (edgeChoice : m=10 ∨ m=11) :
    (if m=10 then 10 else 8)≤p.graph.n := by
  classical
  by_cases has : HasClique p.graph 5
  · have size := minimum_order_thirty p d strict count
    have lower : 26≤total p.graph := CliqueSetBounds.contains_lower _ 5 (by decide) has
    have cap10 : bound 10=26 := by decide +kernel
    have cap11 : bound 11=27 := by decide +kernel
    have capacity := CliqueCapacity.total_le_bound p.graph
    have upper : total p.graph≤27 := by
      rcases edgeChoice with rfl | rfl
      · rw [edges,cap10] at capacity
        omega
      · rwa [edges,cap11] at capacity
    by_cases high : 2≤p.bound
    · have maxCount := high_count_ub p high
      omega
    · have minCount := low_count_lb p (by omega)
      have maxCount := model_ub p
      by_cases fail : p.graph.n<(if m=10 then 10 else 8)
      · rcases edgeChoice with rfl | rfl <;> simp at fail <;> omega
      · omega
  · have maxCount := model_ub p
    rcases edgeChoice with rfl | rfl
    · have lower := without_five_ten p.graph edges has
      simp
      omega
    · have lower := without_five_eleven p.graph edges has
      simp
      omega

def strictFifteenOrder (m : Nat) : Nat :=
  if m≤9 then 29-bound m else if m=10 then 10 else if m=11 then 8 else 6

theorem strict_fifteen (p : Instance) (d : Nat) (strict : 1<d) (count : models .clique p=15*d) :
    strictFifteenOrder (edgeCount p.graph)≤p.graph.n := by
  unfold strictFifteenOrder
  split
  · have lower := CliqueCapacity.threshold_order p 30 (by omega)
    omega
  · split
    · next eq =>
      have result := thirty_ten_eleven p d 10 strict count eq (Or.inl rfl)
      simpa using result
    · split
      · next eq =>
        have result := thirty_ten_eleven p d 11 strict count eq (Or.inr rfl)
        simpa using result
      · exact minimum_order_thirty p d strict count

theorem exact_thirty (p : Instance) (count : models .clique p=30) :
    strictFifteenOrder (edgeCount p.graph)≤p.graph.n :=
  strict_fifteen p 2 (by decide) count

theorem sixty_at_seven (p : Instance) (size : p.graph.n=7) (d : Nat) (strict : 1<d)
    (count : models .clique p=30*d) : 17≤edgeCount p.graph := by
  classical
  let m := edgeCount p.graph
  by_cases notSmall : 17≤m
  · exact notSmall
  · have total_ub := CliqueCapacity.total_le_bound p.graph
    change total p.graph≤bound m at total_ub
    have maxCount := model_ub p
    by_cases small : m≤14
    · have known : ∀ i : Fin 15, bound i.val≤41 := by decide +kernel
      have cap : bound m≤41 := known ⟨m,by omega⟩
      omega
    · have either : m=15 ∨ m=16 := by omega
      by_cases has : HasClique p.graph 6
      · have lower : 57≤total p.graph := CliqueSetBounds.contains_lower _ 6 (by decide) has
        have cap15 : bound 15=57 := by decide +kernel
        have cap16 : bound 16=58 := by decide +kernel
        have cap : bound m≤58 := by rcases either with h | h <;> rw [h] <;> omega
        by_cases high : 2≤p.bound
        · have top := high_count_ub p high
          omega
        · have bottom := low_count_lb p (by omega)
          omega
      · rcases either with h | h
        · have low := without_six_fifteen p.graph h has
          omega
        · have low := without_six_sixteen p.graph h has
          omega

end NPFormal.CliqueSmallOptima
