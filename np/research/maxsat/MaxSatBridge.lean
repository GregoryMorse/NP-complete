import NPFormal.Numeric.NumericRoutes
import NPFormal.SignedWidths
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.MaxSatBridge

def hit {n : Nat} (w : Fin n → Bool) (row : List (Literal n)) : Bool :=
  row.any (fun a => a.eval w)

def score (f : CNF) (w : Fin f.n → Bool) : Nat := (f.clauses.filter (hit w)).length

def misses (f : CNF) (w : Fin f.n → Bool) : Nat :=
  (f.clauses.filter (fun row => !hit w row)).length

theorem score_bound (f : CNF) (w : Fin f.n → Bool) : score f w≤f.clauses.length :=
  List.length_filter_le _ _

theorem score_partition (f : CNF) (w : Fin f.n → Bool) :
    f.clauses.length=score f w+misses f w := by
  simpa [score,misses,List.countP_eq_length_filter] using
    (List.length_eq_countP_add_countP (hit w) (l:=f.clauses))

theorem all_hits (f : CNF) (w : Fin f.n → Bool) :
    f.Satisfied w ↔ ∀ row∈f.clauses, hit w row=true := by
  rw [PalomarBridge.satisfied_iff_all,List.all_eq_true]
  rfl

theorem all_iff_score (f : CNF) (w : Fin f.n → Bool) :
    f.Satisfied w ↔ score f w=f.clauses.length := by
  exact (all_hits f w).trans List.length_filter_eq_length_iff.symm

structure Threshold where
  tape : CNF
  minimum : Int

def accepts (p : Threshold) (w : Fin p.tape.n → Bool) : Prop :=
  p.minimum≤(score p.tape w : Int)

instance (p : Threshold) (w : Fin p.tape.n → Bool) : Decidable (accepts p w) := by
  unfold accepts
  infer_instance

def maxsatProblem : Problem where
  Instance := Threshold
  Witness p := Fin p.tape.n → Bool
  valid := accepts

def unweighted (f : CNF) : Threshold := ⟨f,f.clauses.length⟩

theorem unweighted_iff (f : CNF) (w : Fin f.n → Bool) :
    f.Satisfied w ↔ accepts (unweighted f) w := by
  rw [all_iff_score]
  have le := score_bound f w
  change score f w=f.clauses.length ↔ (f.clauses.length : Int)≤(score f w : Int)
  omega

def sat : ParsimoniousReduction satProblem maxsatProblem where
  map := unweighted
  witnesses f := (WitnessEquiv.refl _).restrict _ _ (unweighted_iff f)

def three : ParsimoniousReduction NumericRoutes.threeSatProblem maxsatProblem where
  map p := unweighted p.val
  witnesses p := sat.witnesses p.val

structure Weighted where
  tape : CNF
  hard : Fin tape.clauses.length → Bool
  weights : Fin tape.clauses.length → Nat
  budget : Nat
  weightBits : Nat
  budgetBits : Nat
  weightBitsPositive : 0<weightBits
  budgetBitsPositive : 0<budgetBits
  weightsFit : ∀ i, weights i<2^weightBits
  budgetFits : budget<2^budgetBits

def softCost (p : Weighted) (w : Fin p.tape.n → Bool) : Nat :=
  ((List.finRange p.tape.clauses.length).map fun i =>
    if p.hard i || hit w (p.tape.clauses.get i) then 0 else p.weights i).sum

def weightedAccepts (p : Weighted) (w : Fin p.tape.n → Bool) : Prop :=
  (∀ i, p.hard i=true → hit w (p.tape.clauses.get i)=true) ∧ softCost p w≤p.budget

instance (p : Weighted) (w : Fin p.tape.n → Bool) : Decidable (weightedAccepts p w) := by
  unfold weightedAccepts
  infer_instance

def weightedProblem : Problem where
  Instance := Weighted
  Witness p := Fin p.tape.n → Bool
  valid := weightedAccepts

def allHard (f : CNF) : Weighted where
  tape := f
  hard _ := true
  weights _ := 0
  budget := 0
  weightBits := 1
  budgetBits := 1
  weightBitsPositive := by decide
  budgetBitsPositive := by decide
  weightsFit _ := by decide
  budgetFits := by decide

private theorem hard_cost (f : CNF) (w : Fin f.n → Bool) : softCost (allHard f) w=0 := by
  simp [softCost,allHard,List.map_const',List.sum_replicate_nat]

theorem weighted_iff (f : CNF) (w : Fin f.n → Bool) :
    f.Satisfied w ↔ weightedAccepts (allHard f) w := by
  unfold weightedAccepts
  rw [all_hits,hard_cost]
  change (∀ row∈f.clauses, hit w row=true) ↔
    (∀ i : Fin f.clauses.length, true=true → hit w (f.clauses.get i)=true) ∧ 0≤0
  constructor
  · intro rows
    exact ⟨fun i _ => rows _ (List.get_mem _ _),Nat.zero_le _⟩
  · rintro ⟨rows,_⟩ row mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact rows i rfl

def weightedSat : ParsimoniousReduction satProblem weightedProblem where
  map := allHard
  witnesses f := (WitnessEquiv.refl _).restrict _ _ (weighted_iff f)

def weightedThree : ParsimoniousReduction NumericRoutes.threeSatProblem weightedProblem where
  map f := allHard f.val
  witnesses f := weightedSat.witnesses f.val

def thresholdBits (p : Threshold) : Nat := SignedWidths.width p.minimum

def hardCount (p : Weighted) : Nat :=
  ((List.finRange p.tape.clauses.length).filter p.hard).length

def softCount (p : Weighted) : Nat :=
  ((List.finRange p.tape.clauses.length).filter (fun i => !p.hard i)).length

def weightedPayload (p : Weighted) : Nat :=
  p.tape.clauses.length*(p.weightBits+1)+p.budgetBits

theorem unweighted_parameters (f : CNF) :
    (unweighted f).tape=f ∧ (unweighted f).minimum=(f.clauses.length : Int) ∧
      thresholdBits (unweighted f)=SignedWidths.width (f.clauses.length : Int) :=
  ⟨rfl,rfl,rfl⟩

theorem weighted_parameters (f : CNF) :
    (allHard f).tape=f ∧ hardCount (allHard f)=f.clauses.length ∧ softCount (allHard f)=0 ∧
    (allHard f).weightBits=1 ∧ (allHard f).budgetBits=1 ∧ (allHard f).budget=0 ∧
    weightedPayload (allHard f)=2*f.clauses.length+1 := by
  have allLength : ((List.finRange f.clauses.length).filter (fun _ => true)).length=f.clauses.length := by
    rw [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_finRange]
  have none : ((List.finRange f.clauses.length).filter (fun _ => false)).length=0 := by
    rw [List.filter_eq_nil_iff.mpr (by simp)]
    rfl
  exact ⟨rfl,allLength,none,rfl,rfl,rfl,by simp [weightedPayload,allHard,Nat.mul_comm]⟩

/-- Every target with the same tape has a hard bit and a field of positive
    width per clause and a positive-width budget field. -/
theorem weighted_fixed_tape_minimum (p : Weighted) :
    (allHard p.tape).weightBits≤p.weightBits ∧ (allHard p.tape).budgetBits≤p.budgetBits ∧
    weightedPayload (allHard p.tape)≤weightedPayload p := by
  have a : 1≤p.weightBits := p.weightBitsPositive
  have b : 1≤p.budgetBits := p.budgetBitsPositive
  exact ⟨a,b,Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right a 1)) b⟩

def agrees (f : CNF) (q : Int) : Prop := ∀ w, f.Satisfied w ↔ q≤(score f w : Int)

/-- A word violating exactly one row forces the registered threshold's
    signed field width in the class that only varies this threshold. -/
theorem unweighted_fixed_tape_minimum (f : CNF) (q : Int) (b : Nat) (legal : 0<b)
    (fits : SignedWidths.fits q b) (same : agrees f q)
    (tight : f.clauses=[] ∨ ∃ w, misses f w=1) :
    thresholdBits (unweighted f)≤b := by
  rcases tight with empty | ⟨w,one⟩
  · change SignedWidths.width (f.clauses.length : Int)≤b
    rw [empty]
    have lower : 1≤b := legal
    simpa [SignedWidths.width,SignedWidths.magnitude] using lower
  · have total := score_partition f w
    have bad : ¬f.Satisfied w := fun s => by
      have all := (all_iff_score f w).mp s
      omega
    have rejected := Int.lt_of_not_ge (fun h => bad ((same w).mpr h))
    have least : (f.clauses.length : Int)≤q := by omega
    have nonnegative : 0≤Int.ofNat (2^(b-1)) := Int.natCast_nonneg _
    have lo : -(Int.ofNat (2^(b-1))) ≤ (f.clauses.length : Int) := by omega
    exact SignedWidths.minimum _ _ legal ⟨lo,Int.lt_of_le_of_lt least fits.2⟩

end NPFormal.MaxSatBridge
