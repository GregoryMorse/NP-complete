import SignedCut
import QuadraticNormalize
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.QuboSignedCut
open IntegerSums QuadraticBridge

def incidence (p : Instance) (i : Fin p.n) : Int :=
  total p.terms (fun t => pairCoeff t.first t.second t.coefficient i)

def anchorAmount (p : Instance) (i : Fin p.n) : Int := -2*p.linear i-incidence p i

def anchor (p : Instance) (i : Fin p.n) : SignedCut.Edge (p.n+1) :=
  ⟨0,i.succ,by have h := i.isLt; simp,anchorAmount p i⟩

def pair {n : Nat} (t : Term n) : SignedCut.Edge (n+1) :=
  ⟨t.first.succ,t.second.succ,by simpa using t.ordered,t.coefficient⟩

def raw (p : Instance) : SignedCut.Instance :=
  ⟨p.n+1,((List.finRange p.n).map (anchor p) ++ p.terms.map pair).filter (fun e => e.amount != 0),
    2*(p.constant-p.budget)⟩

def lift {n : Nat} (w : Fin n → Bool) : Fin (n+1) → Bool := Fin.cases false w

def project {n : Nat} (w : Fin (n+1) → Bool) : Fin n → Bool := fun i => w i.succ

@[simp] theorem lift_zero {n : Nat} (w : Fin n → Bool) : lift w 0=false := rfl

@[simp] theorem lift_succ {n : Nat} (w : Fin n → Bool) (i : Fin n) : lift w i.succ=w i := Fin.cases_succ i

theorem anchored_projection {n : Nat} (w : Fin (n+1) → Bool) (h : w 0=false) :
    lift (project w)=w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h.symm
  · exact lift_succ _ j

theorem first_false_succ {n : Nat} (w : Fin (n+1) → Bool) :
    CutBridge.firstFalse (n+1) w ↔ w 0=false := by
  have positive : 0<n+1 := Nat.succ_pos _
  rw [CutBridge.firstFalse,dite_eq_left positive]
  rfl

theorem cut_identity (a b : Bool) : bit (CutRows.cut a b)=bit a+bit b-2*bit (a && b) := by
  cases a <;> cases b <;> decide

theorem incidence_score (p : Instance) (w : Fin p.n → Bool) :
    dot (List.finRange p.n) (incidence p) w =
      total p.terms (fun t => t.coefficient*bit (w t.first)+t.coefficient*bit (w t.second)) := by
  have step (terms : List (Term p.n)) :
      dot (List.finRange p.n) (fun i => total terms (fun t => pairCoeff t.first t.second t.coefficient i)) w =
        total terms (fun t => t.coefficient*bit (w t.first)+t.coefficient*bit (w t.second)) := by
    induction terms with
    | nil => exact total_zero _ _ (fun _ _ => Int.zero_mul _)
    | cons t ts ih =>
      change dot (List.finRange p.n) (fun i => pairCoeff t.first t.second t.coefficient i+
        total ts (fun u => pairCoeff u.first u.second u.coefficient i)) w = _
      have different : t.first≠t.second := fun eq => (Nat.lt_irrefl _ (eq ▸ t.ordered)).elim
      rw [dot_add,dot_pair _ (List.nodup_finRange _) _ _ different (List.mem_finRange _)
        (List.mem_finRange _),ih]
      rfl
  exact step p.terms

theorem filter_amount {n : Nat} (es : List (SignedCut.Edge n)) (w : Fin n → Bool) :
    total (es.filter (fun e => e.amount != 0)) (SignedCut.edgeValue w)=total es (SignedCut.edgeValue w) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases zero : e.amount=0 <;> simp [SignedCut.edgeValue,total,zero] at ih ⊢ <;> omega

theorem anchor_score (p : Instance) (w : Fin p.n → Bool) :
    total ((List.finRange p.n).map (anchor p)) (SignedCut.edgeValue (lift w)) =
      -2*dot (List.finRange p.n) p.linear w - dot (List.finRange p.n) (incidence p) w := by
  simp only [total,List.map_map,Function.comp_def,anchor,SignedCut.edgeValue,lift_zero,
    lift_succ,CutRows.cut,Bool.false_bne]
  change dot (List.finRange p.n) (anchorAmount p) w=_
  have expand : anchorAmount p=(fun i => (-2*p.linear i)+(-1*incidence p i)) := by
    funext i; simp [anchorAmount,Int.sub_eq_add_neg]
  have factor (f : Fin p.n → Int) (c : Int) :
      dot (List.finRange p.n) (fun i => c*f i) w=c*dot (List.finRange p.n) f w := by
    simp only [dot,Int.mul_assoc]
    exact total_scale _ _ _
  rw [expand,dot_add,factor,factor]
  simp [Int.sub_eq_add_neg]

theorem quadratic_score (p : Instance) (w : Fin p.n → Bool) :
    total (p.terms.map pair) (SignedCut.edgeValue (lift w)) =
      dot (List.finRange p.n) (incidence p) w - 2*dot (List.finRange p.terms.length) (weights p) (products p w) := by
  rw [incidence_score]
  have totalProducts :
      dot (List.finRange p.terms.length) (weights p) (products p w)=
        total p.terms (fun t => t.coefficient*bit (w t.first && w t.second)) := by
    exact QuadraticNormalize.total_get p.terms
      (fun t => t.coefficient*bit (w t.first && w t.second))
  rw [totalProducts,← total_scale,Int.sub_eq_add_neg]
  have difference (a b : Term p.n → Int) :
      total p.terms (fun x => a x-b x)=total p.terms a-total p.terms b := by
    have neg := total_scale p.terms (-1) b
    simp only [Int.neg_mul,Int.one_mul] at neg
    rw [Int.sub_eq_add_neg,← neg,← total_add]
    rfl
  rw [← Int.sub_eq_add_neg,← difference]
  simp only [total,List.map_map,Function.comp_def,pair,SignedCut.edgeValue,lift_succ]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [cut_identity,Int.mul_sub,Int.mul_add,Int.mul_left_comm _ 2]

theorem raw_score (p : Instance) (w : Fin p.n → Bool) :
    SignedCut.score (raw p) (lift w)=2*p.constant-2*value p w := by
  change total (((List.finRange p.n).map (anchor p) ++ p.terms.map pair).filter (fun e => e.amount != 0))
    (SignedCut.edgeValue (lift w))=_
  rw [filter_amount]
  have append : total ((List.finRange p.n).map (anchor p)++p.terms.map pair) (SignedCut.edgeValue (lift w)) =
      total ((List.finRange p.n).map (anchor p)) (SignedCut.edgeValue (lift w)) +
        total (p.terms.map pair) (SignedCut.edgeValue (lift w)) := by simp [total,List.sum_append]
  rw [append,anchor_score,quadratic_score,value]
  omega

abbrev output (p : Instance) : SignedCut.Instance := SignedCut.normalize (raw p)

theorem lift_accepts (p : Instance) (w : Fin p.n → Bool) :
    SignedCut.accepts (output p) (lift w) ↔ accepts p w := by
  erw [SignedCut.normalized_accepts]
  change (CutBridge.firstFalse (p.n+1) (lift w) ∧ 2*(p.constant-p.budget)≤SignedCut.score (raw p) (lift w)) ↔ _
  rw [raw_score]
  simp [CutBridge.firstFalse, accepts]
  omega

theorem saturates (p : Instance) (nonnegative : ∀ w,p.budget≤value p w)
    (w : Fin (output p).n → Bool) (anchorOk : CutBridge.firstFalse (output p).n w) :
    SignedCut.score (output p) w≤(output p).threshold := by
  have pin := (first_false_succ (n:=p.n) w).mp anchorOk
  have same := anchored_projection w pin
  change SignedCut.score (SignedCut.normalize (raw p)) w≤_
  apply SignedCut.score_bound_normalized
  rw [← same,raw_score]
  have bound := nonnegative (project w)
  change _≤2*(p.constant-p.budget)
  omega

def witnesses (p : Instance) : WitnessEquiv (Solutions problem p) (Solutions SignedCut.problem (output p)) where
  encode w := ⟨lift w.val,(lift_accepts p w.val).mpr w.property⟩
  decode w := by
    have pin := (first_false_succ (n:=p.n) w.val).mp w.property.1
    have valid := w.property
    rw [← anchored_projection w.val pin] at valid
    exact ⟨project w.val,(lift_accepts p _).mp valid⟩
  decode_encode w := Subtype.ext (funext fun i => lift_succ w.val i)
  encode_decode w := Subtype.ext (anchored_projection w.val ((first_false_succ (n:=p.n) w.val).mp w.property.1))

def reduction : ParsimoniousReduction problem SignedCut.problem := ⟨output,witnesses⟩

end NPFormal.QuboSignedCut
