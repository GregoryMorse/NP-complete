import NPFormal.BooleanCells
import NPFormal.MemoizedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionLogic
open GadgetSubstitution FunctionalBlocks GuardedPrograms

abbrev Wire (N : Nat) := Signed (Fin N)
deriving instance DecidableEq for Signed

inductive Gate where | conj | disj | xor
  deriving DecidableEq

def Gate.apply : Gate → Bool → Bool → Bool
  | .conj,a,b => a && b
  | .disj,a,b => a || b
  | .xor,a,b => a != b

theorem Gate.commutative (g : Gate) (a b : Bool) : g.apply a b=g.apply b a := by
  cases g <;> cases a <;> cases b <;> decide

def Gate.cell {N : Nat} (op : Gate) (a b : Wire N) : Block N 1 :=
  match op with
  | .conj => BooleanCells.conj a b
  | .disj => BooleanCells.disj a b
  | .xor => BooleanCells.xor a b

theorem cell_bit {N : Nat} (op : Gate) (a b : Wire N) (w : Fin N → Bool) :
    (op.cell a b).values w 0=op.apply (a.eval w) (b.eval w) := by cases op <;> rfl

structure Cache (N : Nat) where
  op : Gate
  left : Wire N
  right : Wire N
  value : Wire N

def liftWire {N M : Nat} (grows : N≤M) (w : Wire N) : Wire M :=
  ⟨Fin.castLE grows w.var,w.positive⟩

def Cache.lift {N M : Nat} (grows : N≤M) (c : Cache N) : Cache M :=
  ⟨c.op,liftWire grows c.left,liftWire grows c.right,liftWire grows c.value⟩

def Cache.correct {N : Nat} (c : Cache N) (a : Fin N → Bool) : Prop :=
  c.value.eval a=c.op.apply (c.left.eval a) (c.right.eval a)

structure State (n : Nat) where
  N : Nat
  script : Script n N
  zero : Wire N
  cache : List (Cache N)
  zero_correct : ∀ w,zero.eval (Program.eval (program script) w)=false
  cache_correct : ∀ w c,c∈cache → c.correct (Program.eval (program script) w)

def State.values {n : Nat} (s : State n) (w : Fin n → Bool) : Fin s.N → Bool :=
  Program.eval (program s.script) w

def State.valid {n : Nat} (s : State n) := GuardedPrograms.valid s.script

@[simp] theorem State.zero_eval {n : Nat} (s : State n) (w : Fin n → Bool) :
    s.zero.eval (s.values w)=false := s.zero_correct w

def input {n : Nat} (s : State n) (i : Fin n) : Wire s.N :=
  liftLiteral s.script ⟨i,true⟩

theorem input_values {n : Nat} (s : State n) (i : Fin n) (w : Fin n → Bool) :
    (input s i).eval (s.values w)=w i := GuardedPrograms.liftLiteral_eval s.script ⟨i,true⟩ w

def init (n : Nat) : State n where
  N := n+1
  script := .block (.pure (.nil n)) (BooleanCells.falseValue n)
  zero := helper n 1 0
  cache := []
  zero_correct w := helper_extend (BooleanCells.falseValue n) 0 w
  cache_correct := by simp

structure Keeps {n : Nat} (s t : State n) where
  grows : s.N≤t.N
  values : ∀ w i,t.values w (Fin.castLE grows i)=s.values w i

def Keeps.wire {n : Nat} {s t : State n} (r : Keeps s t) (w : Wire s.N) : Wire t.N := liftWire r.grows w

theorem Keeps.eval {n : Nat} {s t : State n} (r : Keeps s t) (l : Wire s.N) (w : Fin n → Bool) :
    (r.wire l).eval (t.values w)=l.eval (s.values w) := by
  simp [Keeps.wire,liftWire,Signed.eval,r.values]

theorem Keeps.same {n : Nat} (s : State n) : Keeps s s := ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem Keeps.trans {n : Nat} {s t u : State n} (a : Keeps s t) (b : Keeps t u) : Keeps s u where
  grows := Nat.le_trans a.grows b.grows
  values w i := (b.values w (Fin.castLE a.grows i)).trans (a.values w i)

structure Result {n : Nat} (s : State n) (truth : (Fin n → Bool) → Bool) where
  state : State n
  kept : Keeps s state
  bit : Wire state.N
  guard_eq : state.valid=s.valid
  bit_correct : ∀ w,bit.eval (state.values w)=truth w

def intId {N : Nat} (l : Wire N) : Int :=
  if l.positive then Int.ofNat (l.var.val+1) else -Int.ofNat (l.var.val+1)

def sortPair {N : Nat} (a b : Wire N) : Wire N × Wire N :=
  if intId a≤intId b then (a,b) else (b,a)

theorem sorted_truth {N : Nat} (g : Gate) (a b : Wire N) (w : Fin N → Bool) :
    g.apply ((sortPair a b).1.eval w) ((sortPair a b).2.eval w)=g.apply (a.eval w) (b.eval w) := by
  unfold sortPair
  split
  · rfl
  · exact g.commutative _ _

def add {n : Nat} (s : State n) (op : Gate) (a b : Wire s.N) : State n where
  N := s.N+1
  script := .block s.script (op.cell a b)
  zero := signedInput s.zero
  cache := ⟨op,signedInput a,signedInput b,helper s.N 1 0⟩ ::
    s.cache.map (Cache.lift (Nat.le_succ s.N))
  zero_correct w := (signedInput_extend _ _ _).trans (s.zero_correct w)
  cache_correct := by
    intro w c member
    rcases List.mem_cons.mp member with rfl | old
    · simp only [Cache.correct,program,Program.eval,signedInput_extend,helper_extend,cell_bit]
    · obtain ⟨prior,found,rfl⟩ := List.mem_map.mp old
      change (signedInput prior.value).eval (extend (op.cell a b) (s.values w)) =
        prior.op.apply ((signedInput prior.left).eval (extend (op.cell a b) (s.values w)))
          ((signedInput prior.right).eval (extend (op.cell a b) (s.values w)))
      simpa only [signedInput_extend,Cache.correct,State.values] using s.cache_correct w prior found

theorem add_valid {n : Nat} (s : State n) (op : Gate) (a b : Wire s.N) : (add s op a b).valid=s.valid := by
  funext w
  change evaluate .cnf (substitute (lift s.N 1) (guards s.script)) (extend (op.cell a b) (s.values w)) =
    evaluate .cnf (guards s.script) (s.values w)
  rw [evaluate_lift,read_extend]

theorem add_keeps {n : Nat} (s : State n) (op : Gate) (a b : Wire s.N) : Keeps s (add s op a b) where
  grows := Nat.le_succ _
  values w i := congrFun (read_extend (op.cell a b) (s.values w)) i

def memo {n : Nat} (s : State n) (op : Gate) (a b : Wire s.N) :
    Result s (fun w => op.apply (a.eval (s.values w)) (b.eval (s.values w))) := by
  let key := sortPair a b
  let agrees := fun c : Cache s.N => decide (c.op=op ∧ c.left=key.1 ∧ c.right=key.2)
  cases looked : s.cache.find? agrees with
  | some c =>
    have found := List.mem_of_find?_eq_some looked
    have test : agrees c=true := List.find?_some looked
    have same : c.op=op ∧ c.left=key.1 ∧ c.right=key.2 := of_decide_eq_true test
    refine ⟨s,Keeps.same s,c.value,rfl,fun w => ?_⟩
    have hw := s.cache_correct w c found
    change c.value.eval (s.values w)=c.op.apply (c.left.eval (s.values w)) (c.right.eval (s.values w)) at hw
    rw [hw,same.1,same.2.1,same.2.2]
    exact sorted_truth op a b (s.values w)
  | none =>
    refine ⟨add s op key.1 key.2,add_keeps s op key.1 key.2,helper s.N 1 0,add_valid s op key.1 key.2,?_⟩
    intro w
    change (helper s.N 1 0).eval (extend (op.cell key.1 key.2) (s.values w))=_
    rw [helper_extend,cell_bit]
    exact sorted_truth op a b (s.values w)

def simplify {N : Nat} (zero : Wire N) (op : Gate) (a b : Wire N) : Option (Wire N) :=
  match op with
  | .conj =>
    if a=zero ∨ b=zero ∨ a=b.neg then some zero
    else if a=zero.neg then some b
    else if b=zero.neg ∨ a=b then some a else none
  | .disj =>
    if a=zero.neg ∨ b=zero.neg ∨ a=b.neg then some zero.neg
    else if a=zero then some b
    else if b=zero ∨ a=b then some a else none
  | .xor =>
    if a=b then some zero
    else if a=b.neg then some zero.neg
    else if a=zero then some b
    else if b=zero then some a
    else if a=zero.neg then some b.neg
    else if b=zero.neg then some a.neg else none

theorem simplify_sound {N : Nat} (zero : Wire N) (op : Gate) (a b l : Wire N)
    (result : simplify zero op a b=some l) (w : Fin N → Bool) (fixed : zero.eval w=false) :
    l.eval w=op.apply (a.eval w) (b.eval w) := by
  cases op <;> simp only [simplify] at result <;>
    repeat' split at result
  all_goals simp at result
  all_goals
    subst l
    first
    | (rename_i h; rcases h with h|h|h <;>
        simp [Gate.apply,h,fixed,Bool.and_comm,Bool.or_comm])
    | (rename_i h; rcases h with h|h <;>
        simp [Gate.apply,h,fixed,Bool.and_comm,Bool.or_comm])
    | (rename_i h; simp [Gate.apply,h,fixed,Bool.and_comm,Bool.or_comm])

def calculate {n : Nat} (s : State n) (op : Gate) (a b : Wire s.N) :
    Result s (fun w => op.apply (a.eval (s.values w)) (b.eval (s.values w))) := by
  cases folded : simplify s.zero op a b with
  | none => exact memo s op a b
  | some l =>
    exact ⟨s,Keeps.same s,l,rfl,fun w => simplify_sound s.zero op a b l folded (s.values w) (s.zero_correct w)⟩

def guardRows {N : Nat} (zero a b : Wire N) : Formula (Fin N) :=
  if a=zero ∨ b=zero ∨ a=b.neg then []
  else if a=zero.neg then if b=zero.neg then [[]] else [[b.neg]]
  else if b=zero.neg ∨ a=b then [[a.neg]]
  else let row := sortPair a.neg b.neg; [[row.1,row.2]]

theorem guard_truth {N : Nat} (zero a b : Wire N) (w : Fin N → Bool) (fixed : zero.eval w=false) :
    evaluate .cnf (guardRows zero a b) w= !(a.eval w && b.eval w) := by
  unfold guardRows
  split
  · rename_i h
    rcases h with eq|eq|eq <;> simp [evaluate,eq,fixed]
  · split
    · rename_i eq
      split <;> rename_i same <;> simp [evaluate,rowTruth,eq,same,fixed]
    · split
      · rename_i h
        rcases h with eq|eq <;> simp [evaluate,rowTruth,eq,fixed]
      · have ordered := sorted_truth .disj a.neg b.neg w
        change ((sortPair a.neg b.neg).1.eval w || (sortPair a.neg b.neg).2.eval w) =
          (a.neg.eval w || b.neg.eval w) at ordered
        simp only [evaluate,rowTruth,List.all_cons,List.all_nil,List.map_cons,List.map_nil,
          List.any_cons,List.any_nil,Bool.or_false,id_eq,Bool.and_true,ordered,eval_neg,Bool.not_and]

def constrain {n : Nat} (s : State n) (rows : Formula (Fin s.N)) : State n :=
  {s with script := .constrain s.script rows}

theorem constrain_truth {n : Nat} (s : State n) (rows : Formula (Fin s.N)) (w : Fin n → Bool) :
    (constrain s rows).valid w = (s.valid w && evaluate .cnf rows (s.values w)) := by
  exact evaluate_append _ _ _

def excludeBoth {n : Nat} (s : State n) (a b : Wire s.N) : State n :=
  constrain s (guardRows s.zero a b)

theorem exclude_truth {n : Nat} (s : State n) (a b : Wire s.N) (w : Fin n → Bool) :
    (excludeBoth s a b).valid w=(s.valid w && !(a.eval (s.values w) && b.eval (s.values w))) := by
  have fixed : s.zero.eval (s.values w)=false := s.zero_correct w
  rw [excludeBoth,constrain_truth,guard_truth _ _ _ _ fixed]

end NPFormal.DeletionLogic
