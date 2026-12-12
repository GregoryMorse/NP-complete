import CutPathPlan
import QuboSignedCut
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WeightedCutExpansion
open IntegerSums HardPathCuts HardPathGraph CutPathPlan

def unweighted {n : Nat} (e : SignedCut.Edge n) : CutBridge.Edge n := ⟨e.first,e.second,e.ordered⟩

def jobsFor {n : Nat} (e : SignedCut.Edge n) : List (Job n) :=
  if e.amount=1 then [.direct (unweighted e)]
  else List.replicate e.amount.natAbs (.bundle (unweighted e) (decide (e.amount<0)))

def jobs (p : SignedCut.Instance) : List (Job p.n) := p.edges.flatMap jobsFor

def positiveClones {n : Nat} (e : SignedCut.Edge n) : Nat := if 1<e.amount then e.amount.natAbs else 0

def negativeClones {n : Nat} (e : SignedCut.Edge n) : Nat := if e.amount<0 then e.amount.natAbs else 0

abbrev count {n : Nat} (p : List (SignedCut.Edge n)) (f : SignedCut.Edge n → Nat) := (p.map f).sum

def hard (p : SignedCut.Instance) (paths : Nat) : Nat :=
  paths*(2*count p.edges positiveClones+3*count p.edges negativeClones)

def negatives (p : SignedCut.Instance) : Nat := count p.edges negativeClones

def soft (p : SignedCut.Instance) : Nat := count p.edges (fun e => e.amount.natAbs)

def registeredPaths (p : SignedCut.Instance) : Nat := max 2 (soft p+1)

theorem registered_positive (p : SignedCut.Instance) : 2≤registeredPaths p := Nat.le_max_left _ _

theorem phase_bonus (a b : Bool) : link a (!b)=1-link a b := by cases a <;> cases b <;> decide

theorem job_value {n : Nat} (p : Nat) (w : Fin n → Bool) (e : SignedCut.Edge n) :
    total (jobsFor e) (jobScore p w)=SignedCut.edgeValue w e+(negativeClones e : Int)+
      (p : Int)*(2*(positiveClones e : Int)+3*(negativeClones e : Int)) := by
  have counts (x : Job n) : total (List.replicate e.amount.natAbs x) (jobScore p w) =
      (e.amount.natAbs : Int)*jobScore p w x := by simp [total,List.sum_replicate_int]
  by_cases unit : e.amount=1
  · simp [jobsFor,unit,jobScore,unweighted,total,positiveClones,negativeClones,SignedCut.edgeValue,link]
  · by_cases negative : e.amount<0
    · have signed : (e.amount.natAbs : Int)= -e.amount := by omega
      rw [jobsFor,ite_eq_right unit,counts]
      simp only [negative,decide_true,jobScore,ideal,unweighted,phase,ite_true,HardPathCuts.length,
        phase_bonus,positiveClones,negativeClones,SignedCut.edgeValue,signed,
        show ¬1<e.amount by omega,ite_false,Int.natCast_zero,Int.mul_zero,Int.zero_add]
      change (-e.amount)*(1-link (w e.first) (w e.second)+(p : Int)*3) =
        e.amount*link (w e.first) (w e.second)+ -e.amount+(p : Int)*(3* -e.amount)
      simp only [Int.mul_add,Int.mul_sub,Int.mul_one,Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.sub_eq_add_neg]
      ac_rfl
    · have signed : (e.amount.natAbs : Int)=e.amount := by omega
      by_cases zero : e.amount=0
      · simp [jobsFor,unit,zero,total,positiveClones,negativeClones,SignedCut.edgeValue]
      · have grow : 1<e.amount := by omega
        rw [jobsFor,ite_eq_right unit,counts]
        simp [negative,grow,jobScore,ideal,unweighted,phase,HardPathCuts.length,positiveClones,negativeClones,
          SignedCut.edgeValue,link,signed,Int.mul_add]
        ac_rfl

theorem total_flatMap {A B : Type} (xs : List A) (f : A → List B) (g : B → Int) :
    total (xs.flatMap f) g=total xs (fun x => total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : total (xs.flatMap f) g=total xs (fun x => total (f x) g) := ih
    change (List.map g (f x++xs.flatMap f)).sum = _
    rw [List.map_append,List.sum_append]
    change total (f x) g+total (xs.flatMap f) g=_
    rw [h]
    rfl

theorem cast_count {n : Nat} (xs : List (SignedCut.Edge n)) (f : SignedCut.Edge n → Nat) :
    (count xs f : Int)=total xs (fun e => (f e : Int)) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    change ((f e+count es f : Nat) : Int) = (f e : Int)+total es (fun x => (f x : Int))
    rw [Int.natCast_add,ih]

theorem expanded_score (p : SignedCut.Instance) (paths : Nat) (w : Fin p.n → Bool) :
    total (jobs p) (jobScore paths w)=SignedCut.score p w+(negatives p : Int)+(hard p paths : Int) := by
  rw [jobs,total_flatMap]
  have compare := total_congr p.edges _ _ (fun e _ => job_value paths w e)
  rw [compare]
  simp only [SignedCut.score,negatives,hard,total_add,total_scale,← cast_count,Int.natCast_mul,Int.natCast_add]
  rfl

def plan (p : SignedCut.Instance) (paths : Nat) (enough : 2≤paths) : Plan p.n :=
  build paths enough (start p.n) (jobs p)

theorem plan_score (p : SignedCut.Instance) (paths : Nat) (enough : 2≤paths) (w : Fin p.n → Bool) :
    (plan p paths enough).maximum w=SignedCut.score p w+(negatives p : Int)+(hard p paths : Int) := by
  rw [plan,build_maximum,expanded_score]
  exact Int.zero_add _

def earlier {n : Nat} (a b : CutBridge.Edge n) : Bool :=
  decide (a.first.val<b.first.val ∨ a.first=b.first ∧ a.second.val≤b.second.val)

def output (p : SignedCut.Instance) (paths : Nat) (enough : 2≤paths) : CutBridge.Instance :=
  let q := plan p paths enough
  ⟨q.dim,q.edges.mergeSort earlier,p.threshold+(negatives p : Int)+(hard p paths : Int)⟩

theorem perm_score {n : Nat} (a b : List (CutBridge.Edge n)) (h : a.Perm b) (w : Fin n → Bool) :
    edgeScore a w=edgeScore b w := by
  induction h with
  | nil => rfl
  | cons e h ih => simpa [edgeScore,total] using congrArg (fun z => link (w e.first) (w e.second)+z) ih
  | swap e f rest => simp [edgeScore,total,Int.add_left_comm]
  | trans _ _ left right => exact left.trans right

theorem score_output (p : SignedCut.Instance) (paths : Nat) (enough : 2≤paths)
    (w : Fin (plan p paths enough).dim → Bool) :
    CutBridge.score (CutBridge.cutBits (output p paths enough) w) =
      edgeScore (plan p paths enough).edges w := by
  let es := (plan p paths enough).edges.mergeSort earlier
  change total (List.finRange es.length) (fun i => (fun e : CutBridge.Edge (plan p paths enough).dim =>
    link (w e.first) (w e.second)) (es.get i))=_
  erw [QuadraticNormalize.total_get es (fun e => link (w e.first) (w e.second))]
  exact perm_score _ _ (List.mergeSort_perm _ _) w

theorem anchor_retained (p : SignedCut.Instance) (paths : Nat) (enough : 2≤paths) (nonempty : 0<p.n)
    (w : Fin (plan p paths enough).dim → Bool) :
    CutBridge.firstFalse (plan p paths enough).dim w ↔
      CutBridge.firstFalse p.n (project (plan p paths enough).contains w) := by
  have target : 0<(plan p paths enough).dim := Nat.lt_of_lt_of_le nonempty (plan p paths enough).contains
  rw [CutBridge.firstFalse,CutBridge.firstFalse,dite_eq_left target,dite_eq_left nonempty]
  rfl

theorem accepted_iff (p : SignedCut.Instance) (paths : Nat) (enough : 2≤paths) (nonempty : 0<p.n)
    (saturates : ∀ w,CutBridge.firstFalse p.n w → SignedCut.score p w≤p.threshold)
    (w : Fin (plan p paths enough).dim → Bool) :
    let q := plan p paths enough
    CutBridge.accepts (output p paths enough) w ↔
      SignedCut.accepts p (project q.contains w) ∧ q.extend (project q.contains w)=w := by
  dsimp only
  let q := plan p paths enough
  let src := project q.contains w
  have anchor := anchor_retained p paths enough nonempty w
  have score := score_output p paths enough w
  have optimum := plan_score p paths enough src
  have graph := q.exact w
  unfold CutBridge.accepts
  change (CutBridge.firstFalse q.dim w ∧
    p.threshold+(negatives p : Int)+(hard p paths : Int)≤CutBridge.score (CutBridge.cutBits (output p paths enough) w)) ↔ _
  rw [anchor,score]
  change (CutBridge.firstFalse p.n src ∧ p.threshold+(negatives p : Int)+(hard p paths : Int)≤edgeScore q.edges w) ↔
    ((CutBridge.firstFalse p.n src ∧ p.threshold≤SignedCut.score p src) ∧ q.extend src=w)
  constructor
  · intro ⟨first,good⟩
    have bound := saturates src first
    have limit := graph.1
    change edgeScore q.edges w≤q.maximum src at limit
    change q.maximum src=SignedCut.score p src+(negatives p : Int)+(hard p paths : Int) at optimum
    refine ⟨⟨first,by omega⟩,graph.2.mp ?_⟩
    change edgeScore q.edges w=q.maximum src
    omega
  · rintro ⟨⟨first,base⟩,same⟩
    have equal := graph.2.mpr same
    change edgeScore q.edges w=q.maximum src at equal
    change q.maximum src=SignedCut.score p src+(negatives p : Int)+(hard p paths : Int) at optimum
    exact ⟨first,by omega⟩

def witnesses (p : SignedCut.Instance) (paths : Nat) (enough : 2≤paths) (nonempty : 0<p.n)
    (saturates : ∀ w,CutBridge.firstFalse p.n w → SignedCut.score p w≤p.threshold) :
    WitnessEquiv (Solutions SignedCut.problem p) (Solutions CutBridge.problem (output p paths enough)) :=
  let q := plan p paths enough
  let iff := accepted_iff p paths enough nonempty saturates
  { encode w := by
      let word : Fin p.n → Bool := w.val
      refine ⟨q.extend word,(iff _).mpr ?_⟩
      change SignedCut.accepts p (project q.contains (q.extend word)) ∧
        q.extend (project q.contains (q.extend word))=q.extend word
      rw [q.projects]
      exact ⟨w.property,rfl⟩
    decode w := ⟨project q.contains w.val,((iff _).mp w.property).1⟩
    decode_encode w := Subtype.ext (q.projects w.val)
    encode_decode w := Subtype.ext (((iff _).mp w.property).2) }

end NPFormal.WeightedCutExpansion
