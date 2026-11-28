import NPFormal.ExactCover.CompactCoverILP
import NPFormal.ExactCover.ExactCoverCNF
import NPFormal.ClausalFrontend
import NPFormal.FiniteResolution
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SparseCover

structure Instance where
  elements : Nat
  rows : List (List (Fin elements))

def fromNumericRows (u : Nat) (rows : List (List Nat)) : Except String Instance := do
  let parsed ← rows.mapM (fun row => row.mapM (fun e =>
    if fit : e<u then pure (⟨e,fit⟩ : Fin u) else throw "element outside universe"))
  pure ⟨u,parsed⟩

def indexed (p : Instance) : IndexedExactCover.Instance :=
  ⟨p.elements,p.rows.length,fun i e => (p.rows.get i).contains e⟩

def problem : Problem where
  Instance := Instance
  Witness p := Fin p.rows.length → Bool
  valid p := IndexedExactCover.valid (indexed p)

def distinct {n : Nat} (xs : List (Fin n)) : List (Fin n) :=
  xs.foldr (fun a ys => ys.insert a) []

@[simp] theorem distinct_mem {n : Nat} (e : Fin n) (xs : List (Fin n)) : e∈distinct xs ↔ e∈xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change e∈(distinct rest).insert a ↔ e∈a::rest
    rw [List.mem_insert_iff,List.mem_cons,ih]

theorem distinct_nodup {n : Nat} (xs : List (Fin n)) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons a rest ih =>
    change ((distinct rest).insert a).Nodup
    by_cases seen : a∈distinct rest
    · rw [List.insert_of_mem seen]; exact ih
    · rw [List.insert_of_not_mem seen]; exact List.nodup_cons.mpr ⟨seen,ih⟩

theorem distinct_length {n : Nat} (xs : List (Fin n)) : (distinct xs).length≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    change ((distinct rest).insert a).length≤rest.length+1
    rw [List.length_insert]
    split <;> omega

def omitted (p : Instance) : Bool := decide ((distinct p.rows.flatten).length<p.elements)

theorem seen_iff (p : Instance) (e : Fin p.elements) :
    e∈distinct p.rows.flatten ↔ ∃ i,(indexed p).has i e=true := by
  rw [distinct_mem,List.mem_flatten]
  constructor
  · rintro ⟨row,listed,present⟩
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp listed
    refine ⟨i,?_⟩
    change (p.rows.get i).contains e=true
    rw [eq]
    exact List.contains_iff_mem.mpr present
  · rintro ⟨i,present⟩
    exact ⟨p.rows.get i,List.get_mem _ _,List.contains_iff_mem.mp present⟩

theorem zero_iff (p : Instance) (e : Fin p.elements) :
    CompactCoverILP.frequency (indexed p) e=0 ↔ e∉distinct p.rows.flatten := by
  rw [seen_iff]
  unfold CompactCoverILP.frequency CompactCoverILP.support
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  constructor
  · intro empty found
    obtain ⟨r,h⟩ := found
    have no := empty r (List.mem_finRange r)
    simp [h] at no
  · intro empty r _
    exact fun h => empty ⟨r,h⟩

theorem omitted_iff (p : Instance) : omitted p=true ↔ CompactCoverILP.missing (indexed p) := by
  classical
  unfold omitted CompactCoverILP.missing
  rw [decide_eq_true_eq]
  constructor
  · intro few
    by_cases none : ∃ e,CompactCoverILP.frequency (indexed p) e=0
    · exact none
    have all (e : Fin p.elements) : e∈distinct p.rows.flatten := by
      by_cases seen : e∈distinct p.rows.flatten
      · exact seen
      · exact (none ⟨e,(zero_iff p e).mpr seen⟩).elim
    have enough := (List.nodup_finRange p.elements).length_le_of_subset (fun e _ => all e)
    rw [List.length_finRange] at enough
    omega
  · rintro ⟨e,gap⟩
    let seen := distinct p.rows.flatten
    have lacks : e∉seen := (zero_iff p e).mp gap
    have included : seen ⊆ (List.finRange p.elements).filter (fun a => a != e) := by
      intro a here
      apply List.mem_filter.mpr
      exact ⟨List.mem_finRange _,bne_iff_ne.mpr (fun h : a=e => lacks (h ▸ here))⟩
    have almost := (distinct_nodup p.rows.flatten).length_le_of_subset included
    have shorter : ((List.finRange p.elements).filter (fun a => a != e)).length<(List.finRange p.elements).length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨e,List.mem_finRange _,by simp⟩
    have fewer : ((List.finRange p.elements).filter (fun a => a != e)).length<p.elements := by
      simpa only [List.length_finRange] using shorter
    exact Nat.lt_of_le_of_lt almost fewer

theorem live_bound (p : Instance) (live : omitted p=false) : p.elements≤p.rows.flatten.length := by
  have retained := distinct_length p.rows.flatten
  have enough : ¬(distinct p.rows.flatten).length<p.elements := by simpa [omitted] using live
  omega

/-- A checked obstruction can select the same empty target before evaluating
    an ordinary compiler. The caller supplies the witness law for the test. -/
def withObstruction {P Q : Problem} (live : ParsimoniousReduction P Q)
    (test : P.Instance → Bool) (rejects : ∀ p,test p=true → Solutions P p → False)
    (dead : Q.Instance) (empty : Solutions Q dead → False) : ParsimoniousReduction P Q where
  map p := if test p then dead else live.map p
  witnesses p := by
    by_cases gap : test p=true
    · simp only [ite_eq_left gap]
      exact FiniteResolution.empty (rejects p gap) empty
    · simp only [ite_eq_right gap]
      exact live.witnesses p

def inflate : ParsimoniousReduction problem IndexedExactCover.problem :=
  ⟨indexed,fun _ => WitnessEquiv.refl _⟩

/-- A sparse preflight checks only stored incidences before the live map. -/
def preflight {Q : Problem} (live : ParsimoniousReduction IndexedExactCover.problem Q)
    (dead : Q.Instance) (empty : Solutions Q dead → False) : ParsimoniousReduction problem Q :=
  withObstruction (inflate.trans live) omitted
    (fun p h => CompactCoverILP.missing_empty (indexed p) ((omitted_iff p).mp h)) dead empty

private def indexedMissing (p : IndexedExactCover.Instance) : Bool := decide (CompactCoverILP.missing p)

private theorem indexed_missing_iff (p : IndexedExactCover.Instance) :
    indexedMissing p=true ↔ CompactCoverILP.missing p := by simp [indexedMissing]

def indexedPreflight {Q : Problem} (live : ParsimoniousReduction IndexedExactCover.problem Q)
    (dead : Q.Instance) (empty : Solutions Q dead → False) : ParsimoniousReduction IndexedExactCover.problem Q :=
  withObstruction live indexedMissing
    (fun p h => CompactCoverILP.missing_empty p ((indexed_missing_iff p).mp h)) dead empty

theorem preflight_refines {Q : Problem} (live : ParsimoniousReduction IndexedExactCover.problem Q)
    (dead : Q.Instance) (empty : Solutions Q dead → False) (p : Instance) :
    (preflight live dead empty).map p=(indexedPreflight live dead empty).map (indexed p) := by
  change (if omitted p=true then dead else live.map (indexed p))=
    (if indexedMissing (indexed p)=true then dead else live.map (indexed p))
  by_cases gap : omitted p=true
  · rw [ite_eq_left gap,ite_eq_left ((indexed_missing_iff (indexed p)).mpr ((omitted_iff p).mp gap))]
  · have liveHere : ¬ indexedMissing (indexed p)=true :=
      fun h => gap ((omitted_iff p).mpr ((indexed_missing_iff (indexed p)).mp h))
    rw [ite_eq_right gap,ite_eq_right liveHere]

def cnf (narrow : Bool) (mode : ExactCoverCNF.Mode) : ParsimoniousReduction problem satProblem :=
  preflight ⟨ExactCoverCNF.output narrow mode,ExactCoverCNF.witnesses narrow mode⟩
    ClausalFrontend.falseCNF ClausalFrontend.false_empty

def sat (mode : ExactCoverCNF.Mode) : ParsimoniousReduction problem satProblem :=
  cnf false mode

def narrowFalse : NumericRoutes.threeSatProblem.Instance :=
  ⟨ClausalFrontend.falseCNF,by
    intro row member
    change row ∈ [[]] at member
    rcases List.mem_singleton.mp member with rfl
    exact Nat.zero_le _⟩

theorem narrow_false_empty (w : Solutions NumericRoutes.threeSatProblem narrowFalse) : False :=
  ClausalFrontend.false_empty w

def three (mode : ExactCoverCNF.Mode) : ParsimoniousReduction problem NumericRoutes.threeSatProblem :=
  preflight (ExactCoverCNF.three mode) narrowFalse narrow_false_empty

def indexedSat (mode : ExactCoverCNF.Mode) : ParsimoniousReduction IndexedExactCover.problem satProblem :=
  indexedPreflight (ExactCoverCNF.sat mode) ClausalFrontend.falseCNF ClausalFrontend.false_empty

def indexedThree (mode : ExactCoverCNF.Mode) : ParsimoniousReduction IndexedExactCover.problem NumericRoutes.threeSatProblem :=
  indexedPreflight (ExactCoverCNF.three mode) narrowFalse narrow_false_empty

theorem three_to_cnf (mode : ExactCoverCNF.Mode) (p : Instance) :
    ((three mode).map p).val=(cnf true mode).map p := by
  change (if omitted p=true then narrowFalse else (ExactCoverCNF.three mode).map (indexed p)).val=
    (if omitted p=true then ClausalFrontend.falseCNF else ExactCoverCNF.output true mode (indexed p))
  by_cases h : omitted p=true
  · rw [ite_eq_left h,ite_eq_left h] <;> rfl
  · rw [ite_eq_right h,ite_eq_right h] <;> rfl

theorem cnf_emitted (narrow : Bool) (mode : ExactCoverCNF.Mode) (p : Instance) :
    let q := (cnf narrow mode).map p
    let c := ExactCoverCNF.expected narrow mode (indexed p)
    q.n=(if omitted p then 0 else p.rows.length+c.helpers) ∧
      q.clauses.length=(if omitted p then 1 else c.clauses) ∧
      (q.clauses.map List.length).sum=(if omitted p then 0 else c.occurrences) ∧
      ClauseCosts.width q.clauses=(if omitted p then 0 else c.width) := by
  dsimp only
  by_cases gap : omitted p=true
  · have selected : (cnf narrow mode).map p=ClausalFrontend.falseCNF := ite_eq_left gap
    rw [selected]
    simp [gap,ClausalFrontend.falseCNF,ClauseCosts.width]
  · have selected : (cnf narrow mode).map p=ExactCoverCNF.output narrow mode (indexed p) := ite_eq_right gap
    rw [selected]
    simpa only [ite_eq_right gap,show (indexed p).rows=p.rows.length from rfl] using
      ExactCoverCNF.emitted narrow mode (indexed p)

def ilp : ParsimoniousReduction problem BinaryILP.problem :=
  preflight CompactCoverILP.reduction BinaryILP.falseInstance BinaryILP.false_empty

theorem ilp_refines (p : Instance) : ilp.map p=CompactCoverILP.output (indexed p) := by
  change (if omitted p=true then BinaryILP.falseInstance else CompactCoverILP.output (indexed p))=_
  by_cases gap : omitted p=true
  · rw [ite_eq_left gap,CompactCoverILP.output,ite_eq_left ((omitted_iff p).mp gap)]
  · rw [ite_eq_right gap]

theorem ilp_emitted (p : Instance) :
    let q := ilp.map p
    let b := CompactCoverILP.bits (indexed p)
    let m := CompactCoverILP.rowCount (indexed p)
    q.n=(if omitted p then 0 else p.rows.length) ∧
      q.rows.length=(if omitted p then 1 else m) ∧
      BinaryILP.nonzeros q=(if omitted p then 0 else CompactCoverILP.nonzeroCount (indexed p)) ∧
      q.coefficientBits=(if omitted p then 1 else b) ∧ q.rhsBits=(if omitted p then 1 else b) ∧
      BinaryILP.payload q=(if omitted p then 1 else p.rows.length*m*b+m*b) := by
  dsimp only
  rw [ilp_refines]
  by_cases gap : omitted p=true
  · have selected : CompactCoverILP.output (indexed p)=BinaryILP.falseInstance :=
      ite_eq_left ((omitted_iff p).mp gap)
    rw [selected]
    simpa only [ite_eq_left gap] using BinaryILP.false_parameters
  · have present : ¬CompactCoverILP.missing (indexed p) := fun h => gap ((omitted_iff p).mpr h)
    have selected : CompactCoverILP.output (indexed p)=CompactCoverILP.live (indexed p) := ite_eq_right present
    rw [selected]
    simpa only [ite_eq_right gap,show (indexed p).rows=p.rows.length from rfl] using
      CompactCoverILP.emitted_live (indexed p)

/-- Dense output payload is polynomial in explicit rows and stored incidences,
    even when the binary universe declaration is much larger. -/
theorem ilp_payload_bound (p : Instance) :
    BinaryILP.payload (ilp.map p)≤1+p.rows.length*(2*p.rows.flatten.length)*2+2*p.rows.flatten.length*2 := by
  by_cases gap : omitted p=true
  · have exactSize := (ilp_emitted p).2.2.2.2.2
    rw [ite_eq_left gap] at exactSize
    omega
  · let q := IndexedExactCover.ilp (indexed p)
    have prior : BinaryILP.payload (ilp.map p)≤BinaryILP.payload q := by
      rw [ilp_refines]
      exact (CompactCoverILP.dominates_reference (indexed p)).2.2.2.2.2
    have enough := live_bound p (Bool.eq_false_iff.mpr gap)
    have rows : q.rows.length≤2*p.rows.flatten.length := by
      change (IndexedExactCover.ilp (indexed p)).rows.length≤_
      rw [IndexedExactCover.row_count]
      exact Nat.mul_le_mul_left 2 enough
    have coef : q.coefficientBits≤2 := by
      change (IndexedExactCover.ilp (indexed p)).coefficientBits≤2
      rw [IndexedExactCover.coefficient_width]
      split <;> decide
    have rhs : q.rhsBits≤2 := by
      change (IndexedExactCover.ilp (indexed p)).rhsBits≤2
      rw [IndexedExactCover.right_width]
      split <;> decide
    have dense : BinaryILP.payload q≤p.rows.length*(2*p.rows.flatten.length)*2+2*p.rows.flatten.length*2 :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) rows) coef) (Nat.mul_le_mul rows rhs)
    omega

/-- A satisfiability-preserving reduction on the omitted-element branch
    must have at least the size of the canonical false CNF. -/
theorem false_sat_minimum (f : CNF) (empty : Solutions satProblem f → False) :
    ClausalFrontend.falseCNF.n≤f.n ∧ ClausalFrontend.falseCNF.clauses.length≤f.clauses.length ∧
      (ClausalFrontend.falseCNF.clauses.map List.length).sum≤(f.clauses.map List.length).sum ∧
      ClauseCosts.width ClausalFrontend.falseCNF.clauses≤ClauseCosts.width f.clauses := by
  have nonempty : f.clauses≠[] := by
    intro no
    let w : Fin f.n → Bool := fun _ => false
    have good : f.Satisfied w := (PalomarBridge.satisfied_iff_all f w).mpr (by rw [no]; rfl)
    exact empty ⟨w,good⟩
  change 0≤f.n ∧ 1≤f.clauses.length ∧ 0≤(f.clauses.map List.length).sum ∧ 0≤ClauseCosts.width f.clauses
  obtain ⟨c,cs,eq⟩ := List.exists_cons_of_ne_nil nonempty
  exact ⟨Nat.zero_le _,by rw [eq]; simp,Nat.zero_le _,Nat.zero_le _⟩

end NPFormal.SparseCover
