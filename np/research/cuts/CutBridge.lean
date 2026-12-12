import CutRows
import QuadraticBridge
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CutBridge
open BinaryILP IntegerSums

structure Edge (n : Nat) where
  first : Fin n
  second : Fin n
  ordered : first.val < second.val

structure Instance where
  n : Nat
  edges : List (Edge n)
  threshold : Int

def cutBits (p : Instance) (w : Fin p.n → Bool) (i : Fin p.edges.length) : Bool :=
  CutRows.cut (w (p.edges.get i).first) (w (p.edges.get i).second)

def firstFalse (n : Nat) (w : Fin n → Bool) : Prop :=
  if h : 0<n then w ⟨0,h⟩=false else True

def score {e : Nat} (flags : Fin e → Bool) : Int :=
  total (List.finRange e) (fun i => bit (flags i))

def accepts (p : Instance) (w : Fin p.n → Bool) : Prop :=
  firstFalse p.n w ∧ p.threshold ≤ score (cutBits p w)

def problem : Problem where
  Instance := Instance
  Witness p := Fin p.n → Bool
  valid := accepts

def project (p : Instance) (w : Fin (p.n+p.edges.length) → Bool) (i : Fin p.n) : Bool :=
  w (Fin.castAdd p.edges.length i)

def flags (p : Instance) (w : Fin (p.n+p.edges.length) → Bool) (i : Fin p.edges.length) : Bool :=
  w (Fin.natAdd p.n i)

def lift (p : Instance) (w : Fin p.n → Bool) : Fin (p.n+p.edges.length) → Bool :=
  Fin.addCases w (cutBits p w)

def localize (p : Instance) (i : Fin p.edges.length) (r : ProductRows.Row) : Row (p.n+p.edges.length) :=
  ⟨fun j =>
    delta (Fin.castAdd p.edges.length (p.edges.get i).first) r.first j +
    delta (Fin.castAdd p.edges.length (p.edges.get i).second) r.second j +
    delta (Fin.natAdd p.n i) r.output j, r.bound⟩

def blocks (p : Instance) (exact : Bool) : List (Row (p.n+p.edges.length)) :=
  (List.finRange p.edges.length).flatMap (fun i => (CutRows.rows exact).map (localize p i))

def anchor (p : Instance) (h : 0<p.n) : Row (p.n+p.edges.length) :=
  ⟨delta (Fin.castAdd p.edges.length ⟨0,h⟩) 1,0⟩

def anchorRows (p : Instance) : List (Row (p.n+p.edges.length)) :=
  if h : 0<p.n then [anchor p h] else []

def thresholdRow (p : Instance) : Row (p.n+p.edges.length) :=
  ⟨Fin.addCases (fun _ => 0) (fun _ => -1),-p.threshold⟩

def output (p : Instance) (exact : Bool) : BinaryILP.Instance :=
  pack (p.n+p.edges.length) (blocks p exact ++ anchorRows p ++ [thresholdRow p])

theorem localized_lhs (p : Instance) (i : Fin p.edges.length) (r : ProductRows.Row)
    (w : Fin (p.n+p.edges.length) → Bool) :
    (localize p i r).lhs w = ProductRows.lhs r (project p w (p.edges.get i).first)
      (project p w (p.edges.get i).second) (flags p w i) := by
  simp only [localize,Row.lhs,ProductRows.lhs,project,flags,dot_add]
  rw [dot_point _ (List.nodup_finRange _) _ (List.mem_finRange _),
    dot_point _ (List.nodup_finRange _) _ (List.mem_finRange _),
    dot_point _ (List.nodup_finRange _) _ (List.mem_finRange _)]

theorem blocks_iff (p : Instance) (exact : Bool) (w : Fin (p.n+p.edges.length) → Bool) :
    (∀ r ∈ blocks p exact, r.lhs w≤r.rhs) ↔
      ∀ i, CutRows.Required exact (project p w (p.edges.get i).first)
        (project p w (p.edges.get i).second) (flags p w i) := by
  simp only [blocks,List.mem_flatMap,List.mem_map]
  constructor
  · intro rows i
    apply (CutRows.correct exact _ _ _).mp
    intro r mem
    rw [← localized_lhs]
    exact rows _ ⟨i,List.mem_finRange i,r,mem,rfl⟩
  · rintro forward _ ⟨i,_,r,mem,rfl⟩
    rw [localized_lhs]
    exact (CutRows.correct exact _ _ _).mpr (forward i) r mem

theorem anchor_iff (p : Instance) (w : Fin (p.n+p.edges.length) → Bool) :
    (∀ r ∈ anchorRows p, r.lhs w≤r.rhs) ↔ firstFalse p.n (project p w) := by
  by_cases h : 0<p.n
  · simp only [anchorRows,firstFalse,dite_eq_left h,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true, and_true,anchor,Row.lhs,project]
    rw [dot_point _ (List.nodup_finRange _) _ (List.mem_finRange _),Int.one_mul]
    cases w (Fin.castAdd p.edges.length ⟨0,h⟩) <;> decide
  · simp [anchorRows,firstFalse,h]

theorem threshold_lhs (p : Instance) (w : Fin (p.n+p.edges.length) → Bool) :
    (thresholdRow p).lhs w = -score (flags p w) := by
  simp only [thresholdRow,Row.lhs,dot,total,score]
  rw [QuadraticBridge.finRange_add,List.map_append,List.sum_append]
  simp only [List.map_map,Function.comp_def,Fin.addCases_left,Fin.addCases_right,Int.zero_mul]
  rw [List.map_const',List.sum_replicate_int]
  simp only [Int.mul_zero,Int.zero_add]
  change total (List.finRange p.edges.length) (fun i => (-1)*bit (flags p w i)) = _
  rw [total_scale,Int.neg_mul,Int.one_mul]
  rfl

theorem output_iff (p : Instance) (exact : Bool) (w : Fin (p.n+p.edges.length) → Bool) :
    BinaryILP.accepts (output p exact) w ↔
      (∀ i, CutRows.Required exact (project p w (p.edges.get i).first)
        (project p w (p.edges.get i).second) (flags p w i)) ∧
      firstFalse p.n (project p w) ∧ p.threshold≤score (flags p w) := by
  apply (BinaryILP.accepts_iff (output p exact) w).trans
  change (∀ r ∈ blocks p exact ++ anchorRows p ++ [thresholdRow p], r.lhs w≤r.rhs) ↔ _
  simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,blocks_iff,anchor_iff,threshold_lhs,show (thresholdRow p).rhs = -p.threshold from rfl,
    Int.neg_le_neg_iff, and_assoc]

theorem project_lift (p : Instance) (w : Fin p.n → Bool) : project p (lift p w) = w := by
  funext i
  simp [project,lift]

theorem flags_lift (p : Instance) (w : Fin p.n → Bool) : flags p (lift p w) = cutBits p w := by
  funext i
  simp [flags,lift]

theorem lift_project (p : Instance) (w : Fin (p.n+p.edges.length) → Bool)
    (forced : flags p w = cutBits p (project p w)) : lift p (project p w) = w := by
  funext j
  induction j using Fin.addCases with
  | left i => simp [lift,project]
  | right i => simpa [lift,flags] using (congrFun forced i).symm

theorem lift_accepts (p : Instance) (exact : Bool) (w : Fin p.n → Bool) (h : accepts p w) :
    BinaryILP.accepts (output p exact) (lift p w) := by
  rw [output_iff,project_lift,flags_lift]
  exact ⟨fun i => CutRows.exact_at _ _ _,h⟩

theorem exact_iff (p : Instance) (w : Fin (p.n+p.edges.length) → Bool) :
    BinaryILP.accepts (output p true) w ↔
      flags p w = cutBits p (project p w) ∧ accepts p (project p w) := by
  rw [output_iff]
  change (∀ i, flags p w i = cutBits p (project p w) i) ∧
    firstFalse p.n (project p w) ∧ p.threshold≤score (flags p w) ↔ _
  constructor
  · rintro ⟨forced,anchorOk,cutOk⟩
    have same := funext forced
    exact ⟨same,anchorOk,same ▸ cutOk⟩
  · rintro ⟨same,anchorOk,cutOk⟩
    exact ⟨congrFun same,anchorOk,same.symm ▸ cutOk⟩

def witnesses (p : Instance) : WitnessEquiv (Solutions problem p)
    (Solutions BinaryILP.problem (output p true)) where
  encode w := ⟨lift p w.val,lift_accepts p true w.val w.property⟩
  decode w := ⟨project p w.val,((exact_iff p w.val).mp w.property).2⟩
  decode_encode w := Subtype.ext (project_lift p w.val)
  encode_decode w := Subtype.ext (lift_project p w.val ((exact_iff p w.val).mp w.property).1)

def reduction : ParsimoniousReduction problem BinaryILP.problem where
  map p := output p true
  witnesses := witnesses

private theorem total_mono {I : Type} (indices : List I) (f g : I → Int) (le : ∀ i, f i≤g i) :
    total indices f≤total indices g := by
  induction indices with
  | nil => simp [total]
  | cons i rest ih =>
    have head := le i
    change (f i+total rest f≤g i+total rest g)
    omega

theorem project_accepts (p : Instance) (exact : Bool) (w : Fin (p.n+p.edges.length) → Bool)
    (h : BinaryILP.accepts (output p exact) w) : accepts p (project p w) := by
  obtain ⟨relation,anchorOk,thresholdOk⟩ := (output_iff p exact w).mp h
  have compare : score (flags p w) ≤ score (cutBits p (project p w)) :=
    total_mono _ _ _ (fun i => CutRows.bit_mono _ _ _ _ (relation i))
  exact ⟨anchorOk,Int.le_trans thresholdOk compare⟩

theorem decision_iff (p : Instance) :
    (∃ w, accepts p w) ↔ ∃ z, BinaryILP.accepts (output p false) z :=
  ⟨fun ⟨w,h⟩ => ⟨lift p w,lift_accepts p false w h⟩,
   fun ⟨z,h⟩ => ⟨project p z,project_accepts p false z h⟩⟩

/-- At nonpositive thresholds there is a singleton fiber over the all-false
    side, even with one-sided flags. Side projection forces any uniform fiber
    size to be one on those inputs. -/
theorem zero_side_fiber (p : Instance) (exact : Bool) (h : p.threshold ≤ 0) :
    ∃ z : Fin (p.n+p.edges.length) → Bool,
      (BinaryILP.accepts (output p exact) z ∧ project p z = (fun _ => false)) ∧
      ∀ w, (BinaryILP.accepts (output p exact) w ∧ project p w = (fun _ => false)) → w=z := by
  let zero : Fin p.n → Bool := fun _ => false
  have zeroScore : score (cutBits p zero) = 0 := by
    apply total_zero
    intro i _
    rfl
  have zeroAnchor : firstFalse p.n zero := by
    unfold firstFalse
    split <;> trivial
  have accepted : accepts p zero := ⟨zeroAnchor,zeroScore.symm ▸ h⟩
  refine ⟨lift p zero,⟨lift_accepts p exact zero accepted,project_lift p zero⟩,?_⟩
  rintro w ⟨good,side⟩
  have localFlag := ((output_iff p exact w).mp good).1
  have forced : flags p w = cutBits p (project p w) := by
    funext j
    have under := CutRows.bit_mono _ _ _ _ (localFlag j)
    rw [side] at under ⊢
    cases hflag : flags p w j <;> simp [hflag,cutBits,CutRows.cut,bit] at under ⊢
  exact (lift_project p w forced).symm.trans (congrArg (lift p) side)

end NPFormal.CutBridge
