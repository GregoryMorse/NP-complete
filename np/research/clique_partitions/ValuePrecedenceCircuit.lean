import ValuePrecedenceBits
import DeletionUnaryBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ValuePrecedenceCircuit
open GadgetSubstitution DeletionLogic DeletionUnaryBudget ValuePrecedenceBits
open WordCircuits (value)

structure Comparison {n : Nat} (s : State n) (spec : (Fin n → Bool) → Bool × Bool) where
  state : State n
  kept : Keeps s state
  less : Wire state.N
  equal : Wire state.N
  guard_eq : state.valid=s.valid
  reads : ∀ w,(less.eval (state.values w),equal.eval (state.values w))=spec w

def compareDigit {n : Nat} (s : State n) (less equal a b : Wire s.N) :
    Comparison s (fun w => compareStep (less.eval (s.values w),equal.eval (s.values w))
      (a.eval (s.values w)) (b.eval (s.values w))) := by
  let low := calculate s .conj a.neg b
  let candidate := calculate low.state .conj (low.kept.wire equal) low.bit
  let first := low.kept.trans candidate.kept
  let less' := calculate candidate.state .disj (first.wire less) candidate.bit
  let second := first.trans less'.kept
  let diff := calculate less'.state .xor (second.wire a) (second.wire b)
  let third := second.trans diff.kept
  let equal' := calculate diff.state .conj (third.wire equal) diff.bit.neg
  refine ⟨equal'.state,third.trans equal'.kept,(diff.kept.trans equal'.kept).wire less'.bit,
    equal'.bit,equal'.guard_eq.trans (diff.guard_eq.trans (less'.guard_eq.trans
      (candidate.guard_eq.trans low.guard_eq))),?_⟩
  intro w
  apply Prod.ext
  · rw [Keeps.eval,less'.bit_correct,first.eval,candidate.bit_correct,low.kept.eval,low.bit_correct,eval_neg]
    rfl
  · rw [equal'.bit_correct,third.eval,eval_neg,diff.bit_correct,second.eval,second.eval]
    rfl

def compareWires {n : Nat} (s : State n) (x y : List (Wire s.N)) :
    Comparison s (fun w => compare (readList s x w) (readList s y w)) := by
  cases x with
  | nil => exact ⟨s,Keeps.same s,s.zero,s.zero.neg,rfl,fun w => by
      simp [readList,ValuePrecedenceBits.compare,s.zero_eval w]⟩
  | cons a xs =>
    cases y with
    | nil => exact ⟨s,Keeps.same s,s.zero,s.zero.neg,rfl,fun w => by
        simp [readList,ValuePrecedenceBits.compare,s.zero_eval w]⟩
    | cons b ys =>
      let high := compareWires s xs ys
      let low := compareDigit high.state high.less high.equal (high.kept.wire a) (high.kept.wire b)
      refine ⟨low.state,high.kept.trans low.kept,low.less,low.equal,
        low.guard_eq.trans high.guard_eq,?_⟩
      intro w
      rw [low.reads,high.kept.eval,high.kept.eval,high.reads]
      rfl
termination_by x.length

local instance {n : Nat} : BEq (Wire n) := ⟨fun a b => decide (a=b)⟩
local instance {n : Nat} : LawfulBEq (Wire n) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def zeroWord {n : Nat} (s : State n) (xs : List (Wire s.N)) : Bool :=
  xs.all (fun l => l == s.zero)

theorem zero_value {n : Nat} (s : State n) (xs : List (Wire s.N)) (w : Fin n → Bool)
    (zero : zeroWord s xs=true) : value (readList s xs w)=0 := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    have h : b=s.zero ∧ zeroWord s rest=true := by simpa [zeroWord] using zero
    change (b.eval (s.values w)).toNat+2*value (readList s rest w)=0
    rw [h.1,s.zero_eval,ih h.2]
    rfl

def lessEqual {n : Nat} (s : State n) (x y : List (Wire s.N)) (width : x.length=y.length) :
    Result s (fun w => decide (value (readList s x w)≤value (readList s y w))) := by
  by_cases same : x=y
  · exact ⟨s,Keeps.same s,s.zero.neg,rfl,fun w => by simp [same]⟩
  by_cases zero : zeroWord s x=true
  · exact ⟨s,Keeps.same s,s.zero.neg,rfl,fun w => by simp [zero_value s x w zero]⟩
  let c := compareWires s x y
  let g := calculate c.state .disj c.less c.equal
  refine ⟨g.state,c.kept.trans g.kept,g.bit,g.guard_eq.trans c.guard_eq,?_⟩
  intro w
  rw [g.bit_correct]
  change ((c.less.eval (c.state.values w),c.equal.eval (c.state.values w)).1 ||
    (c.less.eval (c.state.values w),c.equal.eval (c.state.values w)).2)=_
  rw [c.reads]
  exact leq_spec _ _ (by simpa only [readList,List.length_map] using width)

def bumpWires {n : Nat} (s : State n) (x : List (Wire s.N)) (carry : Wire s.N) :
    Batch s (fun w => bump (readList s x w) (carry.eval (s.values w))) := by
  cases x with
  | nil => exact ⟨s,Keeps.same s,[carry],rfl,fun _ => rfl⟩
  | cons a rest =>
    let bit := calculate s .xor a carry
    let carry' := calculate bit.state .conj (bit.kept.wire a) (bit.kept.wire carry)
    let kept := bit.kept.trans carry'.kept
    let tail := bumpWires carry'.state (rest.map kept.wire) carry'.bit
    refine ⟨tail.state,kept.trans tail.keep,(carry'.kept.trans tail.keep).wire bit.bit::tail.bits,
      tail.preflight.trans (carry'.guard_eq.trans bit.guard_eq),?_⟩
    intro w
    change ((carry'.kept.trans tail.keep).wire bit.bit).eval (tail.state.values w) ::
      readList tail.state tail.bits w = _
    rw [Keeps.eval,bit.bit_correct,tail.reads,readList_carry,carry'.bit_correct,bit.kept.eval,bit.kept.eval]
    rfl
termination_by x.length
decreasing_by simp

def selectBit {n : Nat} (s : State n) (c a b : Wire s.N) :
    Result s (fun w => choose (c.eval (s.values w)) (a.eval (s.values w)) (b.eval (s.values w))) := by
  let rhs := calculate s .conj c b
  let lhs := calculate rhs.state .conj (rhs.kept.wire c.neg) (rhs.kept.wire a)
  let out := calculate lhs.state .disj (lhs.kept.wire rhs.bit) lhs.bit
  refine ⟨(out.state),(rhs.kept.trans lhs.kept).trans out.kept,out.bit,
    out.guard_eq.trans (lhs.guard_eq.trans rhs.guard_eq),?_⟩
  intro w
  rw [out.bit_correct,lhs.kept.eval,rhs.bit_correct,lhs.bit_correct,rhs.kept.eval,rhs.kept.eval,eval_neg]
  rfl

def selectWires {n : Nat} (s : State n) (c : Wire s.N) (x y : List (Wire s.N)) :
    Batch s (fun w => selectWord (c.eval (s.values w)) (readList s x w) (readList s y w)) := by
  cases x with
  | nil => exact ⟨s,Keeps.same s,[],rfl,fun _ => rfl⟩
  | cons a xs =>
    cases y with
    | nil => exact ⟨s,Keeps.same s,[],rfl,fun _ => rfl⟩
    | cons b ys =>
      let first := selectBit s c a b
      let tail := selectWires first.state (first.kept.wire c) (xs.map first.kept.wire) (ys.map first.kept.wire)
      refine ⟨tail.state,first.kept.trans tail.keep,tail.keep.wire first.bit::tail.bits,
        tail.preflight.trans first.guard_eq,?_⟩
      intro w
      change (tail.keep.wire first.bit).eval (tail.state.values w)::readList tail.state tail.bits w=_
      rw [tail.keep.eval,first.bit_correct,tail.reads,first.kept.eval,readList_carry,readList_carry]
      rfl
termination_by x.length
decreasing_by simp

structure Maximum {n : Nat} (s : State n) (x y : List (Wire s.N)) where
  state : State n
  keep : Keeps s state
  bits : List (Wire state.N)
  guard_eq : state.valid=s.valid
  width : bits.length=x.length
  reads : ∀ w,value (readList state bits w)=max (value (readList s x w)) (value (readList s y w))

def maximum {n : Nat} (s : State n) (x y : List (Wire s.N)) (width : x.length=y.length) :
    Maximum s x y := by
  by_cases same : x=y
  · exact ⟨s,Keeps.same s,y,rfl,width.symm,fun w => by simp [same]⟩
  by_cases left : zeroWord s x=true
  · exact ⟨s,Keeps.same s,y,rfl,width.symm,fun w => by simp [zero_value s x w left]⟩
  by_cases right : zeroWord s y=true
  · exact ⟨s,Keeps.same s,x,rfl,rfl,fun w => by simp [zero_value s y w right]⟩
  let cmp := lessEqual s x y width
  let out := selectWires cmp.state cmp.bit (x.map cmp.kept.wire) (y.map cmp.kept.wire)
  have read (w : Fin n → Bool) :
      readList out.state out.bits w=if value (readList s x w)≤value (readList s y w) then
        readList s y w else readList s x w := by
    rw [out.reads,cmp.bit_correct,readList_carry,readList_carry,select_word]
    · simp
    · simpa only [readList,List.length_map] using width
  refine ⟨out.state,cmp.kept.trans out.keep,out.bits,out.preflight.trans cmp.guard_eq,?_,?_⟩
  · have shape := congrArg List.length (read (fun _ => false))
    split at shape <;> simpa [readList,width] using shape
  · intro w
    rw [read]
    split
    · rename_i le
      exact (Nat.max_eq_right le).symm
    · rename_i gt
      exact (Nat.max_eq_left (Nat.le_of_not_ge gt)).symm

def differences {n : Nat} (s : State n) (x y : List (Wire s.N)) :
    Batch s (fun w => List.zipWith (fun a b => a != b) (readList s x w) (readList s y w)) := by
  cases x with
  | nil => exact ⟨s,Keeps.same s,[],rfl,fun _ => rfl⟩
  | cons a xs =>
    cases y with
    | nil => exact ⟨s,Keeps.same s,[],rfl,fun _ => rfl⟩
    | cons b ys =>
      let first := calculate s .xor a b
      let tail := differences first.state (xs.map first.kept.wire) (ys.map first.kept.wire)
      refine ⟨tail.state,first.kept.trans tail.keep,tail.keep.wire first.bit::tail.bits,
        tail.preflight.trans first.guard_eq,?_⟩
      intro w
      change (tail.keep.wire first.bit).eval (tail.state.values w)::readList tail.state tail.bits w=_
      rw [tail.keep.eval,first.bit_correct,tail.reads,readList_carry,readList_carry]
      rfl
termination_by x.length
decreasing_by simp

end NPFormal.ValuePrecedenceCircuit
