import NPFormal.GadgetSubstitution
import NPFormal.CanonicalColumns
import NPFormal.BitCodes
import NPFormal.CatalogueBridge
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MajorityClosure
open GadgetSubstitution

def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def combine {V : Type} (x y z : V → Bool) : V → Bool :=
  fun i => majority (x i) (y i) (z i)

def Closed {V : Type} (relation : (V → Bool) → Prop) : Prop :=
  ∀ x y z, relation x → relation y → relation z → relation (combine x y z)

theorem signed_eval {V : Type} (literal : Signed V) (x y z : V → Bool) :
    literal.eval (combine x y z) = majority (literal.eval x) (literal.eval y) (literal.eval z) := by
  cases literal with
  | mk i sign =>
    cases sign <;> cases hx : x i <;> cases hy : y i <;> cases hz : z i <;>
      simp [Signed.eval,combine,majority,hx,hy,hz]

theorem binary_or (a b c d e f : Bool) (first : (a || b) = true)
    (second : (c || d) = true) (third : (e || f) = true) :
    (majority a c e || majority b d f) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp_all [majority]

theorem row_closed {V : Type} (row : List (Signed V)) (width : row.length ≤ 2)
    (x y z : V → Bool) (first : row.any (fun l => l.eval x) = true)
    (second : row.any (fun l => l.eval y) = true)
    (third : row.any (fun l => l.eval z) = true) :
    row.any (fun l => l.eval (combine x y z)) = true := by
  cases row with
  | nil => simp at first
  | cons a rest =>
    cases rest with
    | nil =>
      have ax : a.eval x = true := by simpa using first
      have ay : a.eval y = true := by simpa using second
      have az : a.eval z = true := by simpa using third
      simp [signed_eval,ax,ay,az,majority]
    | cons b tail =>
      cases tail with
      | nil =>
        simpa only [List.any_cons,List.any_nil,Bool.or_false,signed_eval] using
          binary_or (a.eval x) (b.eval x) (a.eval y) (b.eval y) (a.eval z) (b.eval z)
            (by simpa using first) (by simpa using second) (by simpa using third)
      | cons c tail => simp at width

theorem evaluate_eq {V : Type} (rows : Formula V) (w : V → Bool) :
    evaluate .cnf rows w = rows.all (fun row => row.any (fun l => l.eval w)) := by
  simp [evaluate,rowTruth,List.any_map,Function.comp_def]

theorem formula_closed {V : Type} (rows : Formula V)
    (width : ∀ row ∈ rows, row.length ≤ 2) :
    Closed (fun w => evaluate .cnf rows w = true) := by
  intro x y z first second third
  rw [evaluate_eq] at first second third ⊢
  apply List.all_eq_true.mpr
  intro row member
  exact row_closed row (width row member) x y z
    (List.all_eq_true.mp first row member) (List.all_eq_true.mp second row member)
    (List.all_eq_true.mp third row member)

def project {V W : Type} (retain : V → W) (w : W → Bool) : V → Bool := fun i => w (retain i)

def Projected {V W : Type} (rows : Formula W) (retain : V → W) (w : V → Bool) : Prop :=
  ∃ extension, evaluate .cnf rows extension = true ∧ project retain extension = w

theorem projected_closed {V W : Type} (rows : Formula W) (retain : V → W)
    (width : ∀ row ∈ rows, row.length ≤ 2) : Closed (Projected rows retain) := by
  rintro x y z ⟨a,ha,ea⟩ ⟨b,hb,eb⟩ ⟨c,hc,ec⟩
  refine ⟨combine a b c,formula_closed rows width a b c ha hb hc,?_⟩
  change combine (project retain a) (project retain b) (project retain c) = combine x y z
  rw [ea,eb,ec]

theorem obstruction {V W : Type} (relation : (V → Bool) → Prop) (notClosed : ¬ Closed relation)
    (rows : Formula W) (retain : V → W) (width : ∀ row ∈ rows, row.length ≤ 2) :
    ¬ (∀ w, relation w ↔ Projected rows retain w) := by
  intro correct
  apply notClosed
  intro x y z first second third
  exact (correct _).mpr (projected_closed rows retain width x y z
    ((correct _).mp first) ((correct _).mp second) ((correct _).mp third))

theorem width_lower {V W : Type} (relation : (V → Bool) → Prop) (notClosed : ¬ Closed relation)
    (rows : Formula W) (retain : V → W) (correct : ∀ w, relation w ↔ Projected rows retain w) :
    ∃ row ∈ rows, 3 ≤ row.length := by
  by_cases wide : ∃ row ∈ rows, 3 ≤ row.length
  · exact wide
  · exfalso
    apply obstruction relation notClosed rows retain ?_ correct
    intro row member
    have small : ¬ 3 ≤ row.length := fun large => wide ⟨row,member,large⟩
    omega

/-- Actual ordinary-model fibers, with the complete Boolean target domain. -/
def fiberCount {b n : Nat} (rows : Formula (Fin n)) (retain : Fin b → Fin n)
    (source : Fin b → Bool) : Nat :=
  ((CanonicalColumns.columns n).values.filter (fun target =>
    evaluate .cnf rows target && decide (project retain target=source))).length

theorem fiberCount_positive {b n : Nat} (rows : Formula (Fin n)) (retain : Fin b → Fin n)
    (source : Fin b → Bool) : 0<fiberCount rows retain source ↔ Projected rows retain source := by
  constructor
  · intro positive
    have nonempty : (CanonicalColumns.columns n).values.filter (fun target =>
        evaluate .cnf rows target && decide (project retain target=source)) ≠ [] := by
      intro empty
      simp [fiberCount,empty] at positive
    obtain ⟨target,member⟩ := List.exists_mem_of_ne_nil _ nonempty
    have selected := Bool.and_eq_true_iff.mp (List.mem_filter.mp member).2
    exact ⟨target,selected.1,of_decide_eq_true selected.2⟩
  · rintro ⟨target,accepted,retained⟩
    apply List.length_pos_of_mem (a:=target)
    exact List.mem_filter.mpr ⟨(CanonicalColumns.columns n).complete target,by simp [accepted,retained]⟩

/-- q=1 is exact; every q>0 has recoverable uniform multiplicity. -/
def Counted {b n : Nat} (relation : (Fin b → Bool) → Prop) (rows : Formula (Fin n))
    (retain : Fin b → Fin n) (q : Nat) : Prop :=
  (∀ source, relation source → fiberCount rows retain source=q) ∧
  (∀ source, ¬ relation source → fiberCount rows retain source=0)

theorem counted_projected {b n : Nat} (relation : (Fin b → Bool) → Prop) (rows : Formula (Fin n))
    (retain : Fin b → Fin n) (q : Nat) (positive : 0<q) (counted : Counted relation rows retain q) :
    ∀ source, relation source ↔ Projected rows retain source := by
  classical
  intro source
  constructor
  · intro accepted
    apply (fiberCount_positive rows retain source).mp
    rw [counted.1 source accepted]
    exact positive
  · intro projected
    have available := (fiberCount_positive rows retain source).mpr projected
    by_cases accepted : relation source
    · exact accepted
    · rw [counted.2 source accepted] at available
      omega

theorem counted_width_lower {b n : Nat} (relation : (Fin b → Bool) → Prop)
    (notClosed : ¬ Closed relation) (rows : Formula (Fin n)) (retain : Fin b → Fin n)
    (q : Nat) (positive : 0<q) (counted : Counted relation rows retain q) :
    ∃ row ∈ rows, 3≤row.length :=
  width_lower relation notClosed rows retain (counted_projected relation rows retain q positive counted)

/-- Transport the existing coded catalogue contract to ordinary projected models.
The complete world inventory and the two codec compatibility laws are explicit. -/
theorem coded_projected {b n : Nat} (relation : (Fin b → Bool) → Prop)
    (rows : Formula (Fin n)) (retain : Fin b → Fin n) (code : Nat → Nat) (wanted : Nat → Bool)
    (code_spec : ∀ u, u<2^n → code u=BitCodes.encode b (project retain (TemplateBridge.world n u)))
    (wanted_spec : ∀ source, relation source ↔ wanted (BitCodes.encode b source)=true)
    (q : Nat) (maximum : Option Nat) (positive : 0<q)
    (valid : CatalogueBridge.FormulaValid .cnf (List.range (2^n)) code wanted q maximum rows) :
    ∀ source, relation source ↔ Projected rows retain source := by
  intro source
  constructor
  · intro accepted
    have enough := (valid.2 (BitCodes.encode b source) ((wanted_spec source).mp accepted)).1
    have nonempty : (RepresentationChecker.fiber (List.range (2^n)) code (BitCodes.encode b source)).filter
        (fun u => evaluate .cnf rows (TemplateBridge.world n u)) ≠ [] := by
      intro empty
      rw [empty,List.length_nil] at enough
      omega
    obtain ⟨u,selected⟩ := List.exists_mem_of_ne_nil _ nonempty
    have member := List.mem_filter.mp selected
    have retained : u∈List.range (2^n) ∧ code u=BitCodes.encode b source := by
      simpa [RepresentationChecker.fiber] using member.1
    have sameCode := (code_spec u (List.mem_range.mp retained.1)).symm.trans retained.2
    refine ⟨TemplateBridge.world n u,member.2,?_⟩
    exact (BitCodes.decode_encode b _).symm.trans
      ((congrArg (TemplateBridge.world b) sameCode).trans (BitCodes.decode_encode b source))
  · rintro ⟨target,accepted,same⟩
    have encoded := valid.1 (BitCodes.encode n target) (List.mem_range.mpr (BitCodes.encode_lt n target))
      (by simpa only [BitCodes.decode_encode] using accepted)
    have atSource : code (BitCodes.encode n target)=BitCodes.encode b source := by
      rw [code_spec _ (BitCodes.encode_lt n target),BitCodes.decode_encode,same]
    rw [atSource] at encoded
    exact (wanted_spec source).mpr encoded

theorem coded_width_lower {b n : Nat} (relation : (Fin b → Bool) → Prop)
    (notClosed : ¬ Closed relation) (rows : Formula (Fin n)) (retain : Fin b → Fin n)
    (code : Nat → Nat) (wanted : Nat → Bool)
    (code_spec : ∀ u, u<2^n → code u=BitCodes.encode b (project retain (TemplateBridge.world n u)))
    (wanted_spec : ∀ source, relation source ↔ wanted (BitCodes.encode b source)=true)
    (q : Nat) (maximum : Option Nat) (positive : 0<q)
    (valid : CatalogueBridge.FormulaValid .cnf (List.range (2^n)) code wanted q maximum rows) :
    ∃ row ∈ rows, 3≤row.length :=
  width_lower relation notClosed rows retain
    (coded_projected relation rows retain code wanted code_spec wanted_spec q maximum positive valid)

def bits (n u : Nat) : Fin n → Bool := fun i => u.testBit i.val

abbrev halfAdder (w : Fin 4 → Bool) : Prop :=
  (w 0).toNat+(w 1).toNat = (w 2).toNat+2*(w 3).toNat

abbrev fullAdder (w : Fin 5 → Bool) : Prop :=
  (w 0).toNat+(w 1).toNat+(w 2).toNat = (w 3).toNat+2*(w 4).toNat

abbrev xorGate (w : Fin 3 → Bool) : Prop := w 2 = (w 0 != w 1)

abbrev andGate (w : Fin 3 → Bool) : Prop := w 2 = (w 0 && w 1)

abbrev orGate (w : Fin 3 → Bool) : Prop := w 2 = (w 0 || w 1)

theorem halfAdder_not_closed : ¬ Closed halfAdder := by
  intro closed
  have forced := closed (bits 4 0) (bits 4 5) (bits 4 6) (by decide) (by decide) (by decide)
  exact (by decide : ¬ halfAdder (combine (bits 4 0) (bits 4 5) (bits 4 6))) forced

theorem fullAdder_not_closed : ¬ Closed fullAdder := by
  intro closed
  have forced := closed (bits 5 0) (bits 5 9) (bits 5 10) (by decide) (by decide) (by decide)
  exact (by decide : ¬ fullAdder (combine (bits 5 0) (bits 5 9) (bits 5 10))) forced

theorem xorGate_not_closed : ¬ Closed xorGate := by
  intro closed
  have forced := closed (bits 3 0) (bits 3 5) (bits 3 6) (by decide) (by decide) (by decide)
  exact (by decide : ¬ xorGate (combine (bits 3 0) (bits 3 5) (bits 3 6))) forced

theorem andGate_not_closed : ¬ Closed andGate := by
  intro closed
  have forced := closed (bits 3 1) (bits 3 2) (bits 3 7) (by decide) (by decide) (by decide)
  exact (by decide : ¬ andGate (combine (bits 3 1) (bits 3 2) (bits 3 7))) forced

theorem orGate_not_closed : ¬ Closed orGate := by
  intro closed
  have forced := closed (bits 3 0) (bits 3 5) (bits 3 6) (by decide) (by decide) (by decide)
  exact (by decide : ¬ orGate (combine (bits 3 0) (bits 3 5) (bits 3 6))) forced

theorem halfAdder_no_width_two {W : Type} (rows : Formula W) (retain : Fin 4 → W)
    (width : ∀ row ∈ rows, row.length ≤ 2) :
    ¬ (∀ w, halfAdder w ↔ Projected rows retain w) :=
  obstruction halfAdder halfAdder_not_closed rows retain width

theorem fullAdder_no_width_two {W : Type} (rows : Formula W) (retain : Fin 5 → W)
    (width : ∀ row ∈ rows, row.length ≤ 2) :
    ¬ (∀ w, fullAdder w ↔ Projected rows retain w) :=
  obstruction fullAdder fullAdder_not_closed rows retain width

theorem xorGate_no_width_two {W : Type} (rows : Formula W) (retain : Fin 3 → W)
    (width : ∀ row ∈ rows, row.length ≤ 2) :
    ¬ (∀ w, xorGate w ↔ Projected rows retain w) :=
  obstruction xorGate xorGate_not_closed rows retain width

theorem andGate_no_width_two {W : Type} (rows : Formula W) (retain : Fin 3 → W)
    (width : ∀ row ∈ rows, row.length ≤ 2) :
    ¬ (∀ w, andGate w ↔ Projected rows retain w) :=
  obstruction andGate andGate_not_closed rows retain width

theorem orGate_no_width_two {W : Type} (rows : Formula W) (retain : Fin 3 → W)
    (width : ∀ row ∈ rows, row.length ≤ 2) :
    ¬ (∀ w, orGate w ↔ Projected rows retain w) :=
  obstruction orGate orGate_not_closed rows retain width

theorem zero_factor_counterexample :
    Counted halfAdder ([[]] : Formula (Fin 4)) id 0 ∧
    ¬ (∀ source, halfAdder source ↔ Projected ([[]] : Formula (Fin 4)) id source) := by
  constructor
  · constructor <;> intro source _ <;> simp [fiberCount,evaluate,rowTruth]
  · intro correct
    obtain ⟨_,accepted,_⟩ := (correct (bits 4 0)).mp (by decide)
    simp [evaluate,rowTruth] at accepted

end NPFormal.MajorityClosure
