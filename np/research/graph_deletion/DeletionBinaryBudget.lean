import DeletionBinaryTree
import DeletionClauseLogic
import DeletionBudgetAttach
import NPFormal.UnsignedBoundClauses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionBinaryBudget
open DeletionLogic DeletionUnaryBudget DeletionBinaryTree TightCoverBudget GadgetSubstitution
open WordCircuits (value)

theorem value_snoc (xs : List Bool) (b : Bool) :
    value (xs++[b])=value xs+2^xs.length*b.toNat := by
  induction xs with
  | nil => simp [value]
  | cons a rest ih =>
    simp only [List.cons_append,value,ih,List.length_cons,Nat.pow_succ,Nat.mul_add]
    rw [show (2^rest.length*2)*b.toNat=2*(2^rest.length*b.toNat) by ac_rfl]
    omega

theorem encode_ofFn (k : Nat) (bits : Fin k → Bool) : value (List.ofFn bits)=BitCodes.encode k bits := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ_last,value_snoc,ih,List.length_ofFn,BitCodes.encode]
    cases b : bits (Fin.last k) <;> simp [b]

def boundRows {n : Nat} (s : State n) (bits : List (Wire s.N)) (k : Nat) : Formula (Fin s.N) :=
  substitute bits.get (UnsignedBoundClauses.bounded bits.length k)

theorem bound_rows_truth {n : Nat} (s : State n) (bits : List (Wire s.N)) (k : Nat)
    (fits : k<2^bits.length) (w : Fin n → Bool) :
    evaluate .cnf (boundRows s bits k) (s.values w)=true ↔ value (readList s bits w)≤k := by
  let read := fun i : Fin bits.length => (bits.get i).eval (s.values w)
  have same : List.ofFn read=readList s bits w := by
    have tape := congrArg (List.map (fun l : Wire s.N => l.eval (s.values w))) (List.ofFn_getElem (xs:=bits))
    rw [List.map_ofFn] at tape
    exact tape
  rw [boundRows,evaluate_substitute,UnsignedBoundClauses.bounded_valid _ _ fits]
  change BitCodes.encode bits.length read≤k ↔ _
  rw [←encode_ofFn,same]

def comparison {n : Nat} (s : State n) (bits : List (Wire s.N)) (k : Nat) : Formula (Fin s.N) :=
  DeletionClauseLogic.normalize s.zero (boundRows s bits k)

theorem comparison_truth {n : Nat} (s : State n) (bits : List (Wire s.N)) (k : Nat)
    (fits : k<2^bits.length) (w : Fin n → Bool) :
    evaluate .cnf (comparison s bits k) (s.values w)=true ↔ value (readList s bits w)≤k := by
  unfold comparison
  rw [DeletionClauseLogic.normalized_truth _ _ _ (s.zero_eval w)]
  exact bound_rows_truth s bits k fits w

def compile (n k : Nat) : State n :=
  let counter := DeletionBinaryTree.compile n
  constrain counter.state (comparison counter.state counter.out.bits k)

theorem initial_valid (n : Nat) (w : Fin n → Bool) : (init n).valid w=true :=
  ((start n 0).budget w).mpr (Nat.le_refl 0)

theorem valid (n k : Nat) (bound : k≤n) (w : Fin n → Bool) :
    (compile n k).valid w=true ↔ selectedCount w≤k := by
  let counter := DeletionBinaryTree.compile n
  have width : counter.out.bits.length=BinaryWidths.width n := counter.out.width.trans (congrArg _ (mass n))
  have fits : k<2^counter.out.bits.length := by rw [width]; exact Nat.lt_of_le_of_lt bound (BinaryWidths.fits n)
  change (constrain counter.state (comparison counter.state counter.out.bits k)).valid w=true ↔ _
  rw [constrain_truth,counter.guard_eq,initial_valid,Bool.true_and,
    comparison_truth _ _ _ fits]
  exact congrArg (·≤k) (DeletionBinaryTree.sum n w) |>.to_iff

def output (n k : Nat) : CNF := GuardedPrograms.output (compile n k).script

def witnesses (n k : Nat) (bound : k≤n) :
    WitnessEquiv {w // selectedCount (n:=n) w≤k} (Solutions satProblem (output n k)) :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => (valid n k bound w).symm)).trans
    (MemoizedPrograms.cachedWitnesses (compile n k).script)

def attachedScript {n : Nat} (g : DeletionBudgetAttach.Groups n) (k : Nat) :
    GuardedPrograms.Script n (compile n k).N :=
  GuardedPrograms.sourceConstraints (compile n k).script (DeletionBudgetAttach.rows g)

def attached {n : Nat} (g : DeletionBudgetAttach.Groups n) (k : Nat) : CNF :=
  GuardedPrograms.output (attachedScript g k)

theorem attached_valid {n : Nat} (g : DeletionBudgetAttach.Groups n) (k : Nat) (bound : k≤n) (w : Fin n → Bool) :
    GuardedPrograms.valid (attachedScript g k) w=true ↔ selectedCount w≤k ∧ DeletionBudgetAttach.hits g w := by
  rw [attachedScript,GuardedPrograms.sourceConstraints_valid,Bool.and_eq_true]
  exact and_congr (valid n k bound w) (DeletionBudgetAttach.rows_truth g w)

def attachedWitnesses {n : Nat} (g : DeletionBudgetAttach.Groups n) (k : Nat) (bound : k≤n) :
    WitnessEquiv (DeletionBudgetAttach.exposed g k) (Solutions satProblem (attached g k)) :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => (attached_valid g k bound w).symm)).trans
    (MemoizedPrograms.cachedWitnesses (attachedScript g k))

theorem minimum_sum_register (n k : Nat) (positive : 0<k) (encode : (Fin n → Bool) → List Bool)
    (sizes : ∀ w,(encode w).length=k) (exactSum : ∀ w,value (encode w)=selectedCount w) :
    BinaryWidths.width n≤k := by
  let all := fun _ : Fin n => true
  have full : selectedCount all=n := by
    have kept : (List.finRange n).filter all=List.finRange n := List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [selectedCount,kept,List.length_finRange]
  have capacity := WordCircuits.value_bound (encode all)
  rw [sizes,exactSum,full] at capacity
  exact BinaryWidths.minimum _ _ positive capacity

end NPFormal.DeletionBinaryBudget
