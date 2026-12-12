import CutBridge
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SignedCut
open IntegerSums

structure Edge (n : Nat) where
  first : Fin n
  second : Fin n
  ordered : first.val<second.val
  amount : Int

structure Instance where
  n : Nat
  edges : List (Edge n)
  threshold : Int

def edgeValue {n : Nat} (w : Fin n → Bool) (e : Edge n) : Int :=
  e.amount*bit (CutRows.cut (w e.first) (w e.second))

def score (p : Instance) (w : Fin p.n → Bool) : Int := total p.edges (edgeValue w)

def accepts (p : Instance) (w : Fin p.n → Bool) : Prop :=
  CutBridge.firstFalse p.n w ∧ p.threshold≤score p w

def problem : Problem := ⟨Instance,fun p => Fin p.n → Bool,accepts⟩

def gcds : List Int → Nat
  | [] => 0
  | a::rest => Nat.gcd a.natAbs (gcds rest)

theorem gcds_dvd (values : List Int) : ∀ a∈values,gcds values ∣ a.natAbs := by
  induction values with
  | nil => simp
  | cons a rest ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl|later
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (ih _ later)

theorem gcds_maximal (values : List Int) (d : Nat) (all : ∀ a∈values,d∣a.natAbs) :
    d∣gcds values := by
  induction values with
  | nil => exact Nat.dvd_zero _
  | cons a rest ih =>
    exact Nat.dvd_gcd (all _ List.mem_cons_self) (ih (fun x seen => all _ (List.mem_cons_of_mem _ seen)))

def coefficients (p : Instance) : List Int := p.threshold::p.edges.map Edge.amount

def scale (p : Instance) : Nat := max 1 (gcds (coefficients p))

theorem scale_positive (p : Instance) : 0<scale p :=
  Nat.lt_of_lt_of_le (by decide : 0<1) (Nat.le_max_left _ _)

theorem scale_dvd (p : Instance) (a : Int) (member : a∈coefficients p) : (scale p : Int)∣a := by
  have fits := gcds_dvd (coefficients p) a member
  by_cases zero : gcds (coefficients p)=0
  · simp [scale,zero]
  · have nonzero : 1≤gcds (coefficients p) := by omega
    have abs : scale p∣a.natAbs := by simpa [scale,Nat.max_eq_right nonzero] using fits
    exact Int.natAbs_dvd_natAbs.mp (by simpa using abs)

theorem scale_largest (p : Instance) (a : Int) (present : a∈coefficients p) (nonzero : a≠0)
    (d : Nat) (common : ∀ x∈coefficients p,(d : Int)∣x) : d∣scale p := by
  have divisor := gcds_maximal (coefficients p) d (fun x hx => by
    simpa using (Int.natAbs_dvd_natAbs.mpr (common x hx)))
  have active : gcds (coefficients p)≠0 := by
    intro zero
    have h := gcds_dvd (coefficients p) a present
    rw [zero] at h
    exact nonzero (Int.natAbs_eq_zero.mp (Nat.zero_dvd.mp h))
  simpa [scale,Nat.max_eq_right (show 1≤gcds (coefficients p) by omega)] using divisor

def normalize (p : Instance) : Instance :=
  ⟨p.n,p.edges.map (fun e => {e with amount := e.amount/scale p}),p.threshold/scale p⟩

theorem scaled_score (p : Instance) (w : Fin p.n → Bool) :
    (scale p : Int)*score (normalize p) w=score p w := by
  unfold score normalize total
  rw [List.map_map]
  change (scale p : Int)*total p.edges (fun e => (e.amount/scale p)*bit
    (CutRows.cut (w e.first) (w e.second)))=total p.edges (edgeValue w)
  rw [← total_scale]
  apply total_congr
  intro e member
  have divisor := scale_dvd p e.amount (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨e,member,rfl⟩))
  have equal := Int.ediv_mul_cancel_of_dvd divisor
  change (scale p : Int)*((e.amount/scale p)*_)=e.amount*_
  have pair : (scale p : Int)*(e.amount/scale p)=e.amount := (Int.mul_comm _ _).trans equal
  rw [← Int.mul_assoc,pair]

theorem scaled_threshold (p : Instance) : (scale p : Int)*(normalize p).threshold=p.threshold := by
  exact Int.mul_comm _ _ |>.trans (Int.ediv_mul_cancel_of_dvd (scale_dvd p p.threshold List.mem_cons_self))

theorem normalized_accepts (p : Instance) (w : Fin p.n → Bool) : accepts (normalize p) w ↔ accepts p w := by
  have pos : (0 : Int)<scale p := by exact_mod_cast scale_positive p
  change (CutBridge.firstFalse p.n w ∧ (normalize p).threshold≤score (normalize p) w) ↔ _
  rw [← Int.mul_le_mul_left pos,scaled_threshold,scaled_score]
  rfl

def normalizedWitnesses (p : Instance) :
    WitnessEquiv (Solutions problem p) (Solutions problem (normalize p)) :=
  (WitnessEquiv.refl _).restrict _ _ (fun w => (normalized_accepts p w).symm)

theorem score_bound_normalized (p : Instance) (w : Fin p.n → Bool) (bound : score p w≤p.threshold) :
    score (normalize p) w≤(normalize p).threshold := by
  have pos : (0 : Int)<scale p := by exact_mod_cast scale_positive p
  apply (Int.mul_le_mul_left pos).mp
  simpa [scaled_score,scaled_threshold] using bound

end NPFormal.SignedCut
