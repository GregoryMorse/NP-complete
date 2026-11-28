import DeletionUnaryBudget
import NPFormal.BinaryWidths
import NPFormal.WordCircuits
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionBinaryAdder
open DeletionLogic DeletionUnaryBudget GadgetSubstitution
open WordCircuits (value rippleBits)

def sumBit (a b c : Bool) : Bool := (a != b) != c
def carryBit (a b c : Bool) : Bool := (a && b) || ((a != b) && c)

theorem sum_cell (a b c : Bool) : FullAdderCell.values a b c 1=sumBit a b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem carry_cell (a b c : Bool) : FullAdderCell.values a b c 2=carryBit a b c := by
  cases a <;> cases b <;> cases c <;> decide

def emitCarry {n : Nat} (s : State n) (a b parity c : Wire s.N) :
    Result s (fun w => (a.eval (s.values w) && b.eval (s.values w)) ||
      (parity.eval (s.values w) && c.eval (s.values w))) := by
  let ab := calculate s .conj a b
  let pc := calculate ab.state .conj (ab.kept.wire parity) (ab.kept.wire c)
  let out := calculate pc.state .disj (pc.kept.wire ab.bit) pc.bit
  refine ⟨out.state,(ab.kept.trans pc.kept).trans out.kept,out.bit,
    out.guard_eq.trans (pc.guard_eq.trans ab.guard_eq),?_⟩
  intro w
  rw [out.bit_correct,pc.kept.eval,ab.bit_correct,pc.bit_correct,ab.kept.eval,ab.kept.eval]
  rfl

structure Digit {n : Nat} (s : State n) (x y c : Wire s.N) (produceCarry : Bool) where
  state : State n
  keeps : Keeps s state
  sum : Wire state.N
  carry : Wire state.N
  guard_eq : state.valid=s.valid
  sum_eq : ∀ w,sum.eval (state.values w)=sumBit (x.eval (s.values w)) (y.eval (s.values w)) (c.eval (s.values w))
  carry_eq : ∀ w,carry.eval (state.values w)=
    (produceCarry && carryBit (x.eval (s.values w)) (y.eval (s.values w)) (c.eval (s.values w)))

def digit {n : Nat} (s : State n) (x y c : Wire s.N) (produceCarry : Bool) : Digit s x y c produceCarry := by
  let p := calculate s .xor x y
  let sum := calculate p.state .xor p.bit (p.kept.wire c)
  let carry := p.kept.trans sum.kept
  have sumLaw (w : Fin n → Bool) :
      sum.bit.eval (sum.state.values w)=sumBit (x.eval (s.values w)) (y.eval (s.values w)) (c.eval (s.values w)) := by
    rw [sum.bit_correct,p.bit_correct,p.kept.eval]
    rfl
  cases produceCarry
  · exact ⟨sum.state,carry,sum.bit,sum.state.zero,sum.guard_eq.trans p.guard_eq,sumLaw,fun w => sum.state.zero_eval w⟩
  · let finish := emitCarry sum.state (carry.wire x) (carry.wire y) (sum.kept.wire p.bit) (carry.wire c)
    refine ⟨finish.state,carry.trans finish.kept,finish.kept.wire sum.bit,finish.bit,
      finish.guard_eq.trans (sum.guard_eq.trans p.guard_eq),?_,?_⟩
    · intro w
      rw [finish.kept.eval,sumLaw]
    · intro w
      rw [finish.bit_correct,carry.eval,carry.eval,sum.kept.eval,p.bit_correct,carry.eval]
      rfl

def pads (x y : List Bool) : Nat → List (Bool × Bool)
  | 0 => []
  | k+1 => (x.head?.getD false,y.head?.getD false)::pads x.tail y.tail k

def padded (x : List Bool) : Nat → List Bool
  | 0 => []
  | k+1 => x.head?.getD false :: padded x.tail k

theorem pad_length (x y : List Bool) (k : Nat) : (pads x y k).length=k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp [pads,ih]

theorem pads_first (x y : List Bool) (k : Nat) : (pads x y k).map Prod.fst=padded x k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp [pads,padded,ih]

theorem pads_second (x y : List Bool) (k : Nat) : (pads x y k).map Prod.snd=padded y k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp [pads,padded,ih]

theorem padded_value (x : List Bool) (k : Nat) (fits : x.length≤k) : value (padded x k)=value x := by
  induction k generalizing x with
  | zero => simp [padded,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)]
  | succ k ih =>
    cases x with
    | nil => simp [padded,value,ih [] (by simp)]
    | cons b rest =>
      simp only [padded,List.head?_cons,Option.getD_some,List.tail_cons,value]
      rw [ih rest (Nat.le_of_succ_le_succ fits)]

def pure (x y : List Bool) (c : Bool) (k : Nat) : List Bool := (rippleBits (pads x y k) c).1

theorem pure_length (x y : List Bool) (c : Bool) (k : Nat) : (pure x y c k).length=k :=
  (WordCircuits.rippleBits_length _ _).trans (pad_length _ _ _)

theorem pure_value (x y : List Bool) (c : Bool) (k : Nat)
    (left : x.length≤k) (right : y.length≤k) (sumFits : value x+value y+c.toNat<2^k) :
    value (pure x y c k)=value x+value y+c.toNat := by
  have total := WordCircuits.rippleBits_mod (pads x y k) c
  rw [pad_length,pads_first,pads_second,padded_value x k left,padded_value y k right,Nat.mod_eq_of_lt sumFits] at total
  exact total

theorem pure_next (x y : List Bool) (c : Bool) (k : Nat) :
    pure x y c (k+1)=
      sumBit (x.head?.getD false) (y.head?.getD false) c ::
        pure x.tail y.tail (carryBit (x.head?.getD false) (y.head?.getD false) c) k := by
  simp only [pure,pads,rippleBits,sum_cell,carry_cell]

theorem unused_carry (x y : List Bool) (c : Bool) (k : Nat) :
    pure x y (decide (0<k) && c) k=pure x y c k := by
  cases k <;> rfl

theorem read_tail {n : Nat} (s : State n) (x : List (Wire s.N)) (w : Fin n → Bool) :
    readList s x.tail w=(readList s x w).tail := by cases x <;> rfl

theorem read_head {n : Nat} (s : State n) (x : List (Wire s.N)) (w : Fin n → Bool) :
    (readAt s x 0).eval (s.values w)=(readList s x w).head?.getD false := by
  rw [readAt_list]
  cases x <;> rfl

def ripple {n : Nat} (s : State n) (x y : List (Wire s.N)) (c : Wire s.N) (k : Nat) :
    Batch s (fun w => pure (readList s x w) (readList s y w) (c.eval (s.values w)) k) := by
  cases k with
  | zero => exact ⟨s,Keeps.same s,[],rfl,fun _ => rfl⟩
  | succ k =>
    let head := digit s (readAt s x 0) (readAt s y 0) c (decide (0<k))
    let tail := ripple head.state (x.tail.map head.keeps.wire) (y.tail.map head.keeps.wire) head.carry k
    refine ⟨tail.state,head.keeps.trans tail.keep,tail.keep.wire head.sum::tail.bits,
      tail.preflight.trans head.guard_eq,?_⟩
    intro w
    change (tail.keep.wire head.sum).eval (tail.state.values w)::readList tail.state tail.bits w=_
    rw [tail.keep.eval,head.sum_eq,tail.reads,head.carry_eq,readList_carry,readList_carry,read_tail,read_tail,
      read_head,read_head,pure_next]
    rw [unused_carry]
termination_by k
decreasing_by omega

theorem ripple_width {n : Nat} (s : State n) (x y : List (Wire s.N)) (c : Wire s.N) (k : Nat) :
    (ripple s x y c k).bits.length=k := by
  have shape := congrArg List.length ((ripple s x y c k).reads (fun _ => false))
  simpa only [readList,List.length_map,pure_length] using shape

end NPFormal.DeletionBinaryAdder
