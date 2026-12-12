import SparseThresholdCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SmallSubsetFrontier
open SubsetDuality (Kind Instance problem)
open SubsetRows (conflicts)
open SubsetCountBounds (models truth truth_iff)
open RankedFifteenBounds (amount)
open RankedSubsetOrder (minimumThreshold smallTarget smallCode)

theorem order_six : ∀ k : Fin 7, ∀ e : Fin 3,
    ∀ q ∈ SparseThresholdCounts.spectra 6 k.val e.val, 15<q → q%15≠0 := by decide +kernel

theorem normalized_threshold_live (kind : Kind) (p : Instance) (live : 0<models kind p) :
    minimumThreshold kind p≤p.graph.n := by
  have witness : ∃ w, truth kind p w=true := by
    apply Classical.byContradiction
    intro none
    have eq := (BooleanBranches.count_zero_iff (truth kind p)).mpr (fun w h => none ⟨w,h⟩)
    exact (Nat.ne_of_gt live) eq
  obtain ⟨w,ok⟩ := witness
  have valid := (SubsetDuality.semantics kind .independent p w).mp ((truth_iff kind p w).mp ok)
  have cap := PinnedThresholdCounts.card_capped (SubsetDuality.convert kind .independent w)
  change (SubsetDuality.output kind .independent p).bound≤_ ∧ _ at valid
  change (SubsetDuality.output kind .independent p).bound.toNat≤p.graph.n
  rw [Int.toNat_le]
  exact Int.le_trans valid.1 (Int.ofNat_le.mpr cap)

theorem strict0_complete (kind : Kind) (p : Instance) (factor : Nat) (strict : 1<factor)
    (same : models kind p=15*factor) :
    (6≤p.graph.n ∧ 3≤(conflicts kind p).length) ∨ 7≤p.graph.n := by
  have floor := RankedSubsetOrder.strict_order_minimum kind 0 factor strict p same
  have six : (RankedSubsetOrder.target kind 1).graph.n=6 := by cases kind <;> decide +kernel
  rw [six] at floor
  by_cases large : 7≤p.graph.n
  · exact Or.inr large
  · have size : p.graph.n=6 := by omega
    by_cases sparse : (conflicts kind p).length≤2
    · have live : 0<models kind p := by rw [same]; omega
      have enough : amount 0≤models kind p := by change 15≤models kind p; omega
      have env := SparseThresholdCounts.comparison_envelope kind p 0 enough
      have inList := env.resolve_left (by omega)
      have k := normalized_threshold_live kind p live
      have strip := congrArg (fun n => SparseThresholdCounts.spectra n (minimumThreshold kind p)
        (conflicts kind p).length) size
      have inside := strip ▸ inList.2
      have cutoff := order_six ⟨minimumThreshold kind p,by omega⟩
        ⟨(conflicts kind p).length,by omega⟩ (models kind p) inside (by omega)
      rw [same] at cutoff
      exact (cutoff (by omega)).elim
    · exact Or.inl ⟨floor,by omega⟩

def zeroConflicts (kind : Kind) : Instance := smallTarget kind 7 2

theorem zeroConflicts_count (kind : Kind) : models kind (zeroConflicts kind)=120 := by
  have exact := SubsetCountBounds.equivalent_count kind _ (smallCode kind 7 2).symm
    (finEnumeration (BitThresholdRank.tail 7 2))
  simpa only [zeroConflicts,finEnumeration,List.length_finRange,
    show BitThresholdRank.tail 7 2=120 by decide +kernel] using exact

theorem zeroConflicts_vector (kind : Kind) :
    let p := zeroConflicts kind
    (p.graph.n,GraphComplements.edgeCount p.graph,p.bound)=
      match kind with
      | .independent => (7,0,2)
      | .cover => (7,0,5)
      | .clique => (7,21,2) := by
  cases kind <;> decide +kernel

def factor (b : Fin 2) : Nat := if b.val=0 then 8 else 4

theorem factor_count : ∀ b : Fin 2, amount b.val*factor b=BitThresholdRank.tail 7 2 := by decide +kernel

theorem factor_positive : ∀ b : Fin 2, 0<factor b := by decide +kernel

def divisorCode (kind : Kind) (b : Fin 2) :
    WitnessEquiv (Fin (amount b.val) × Fin (factor b)) (Solutions (problem kind) (zeroConflicts kind)) :=
  (WitnessEquiv.finProduct _ _ (factor_positive b)).trans
    ((WitnessEquiv.finCast (factor_count b)).trans (smallCode kind 7 2))

def divided {P : Problem} (kind : Kind) (b : P.Instance → Fin 2)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p).val))) :
    UniformReduction P (problem kind) where
  map _ := zeroConflicts kind
  factor p := factor (b p)
  positive p := factor_positive (b p)
  witnesses p := (((source p).product (WitnessEquiv.refl _)).trans (divisorCode kind (b p))).symm

theorem strict1_minimum (kind : Kind) (p : Instance) (divisor : Nat) (strict : 1<divisor)
    (same : models kind p=30*divisor) : 7≤p.graph.n := by
  have floor := RankedSubsetOrder.strict_order_minimum kind 1 divisor strict p same
  have seven : (RankedSubsetOrder.target kind 2).graph.n=7 := by cases kind <;> decide +kernel
  exact seven ▸ floor

end NPFormal.SmallSubsetFrontier
