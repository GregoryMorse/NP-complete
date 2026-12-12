import PseudoBooleanBridge
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ClausalPseudoBoolean
open BinaryILP IntegerSums PseudoBooleanBridge

def contribution {n : Nat} (lit : Literal n) : Fin n → Int :=
  delta lit.index (if lit.positive then -1 else 1)

def negatives {n : Nat} (clause : List (Literal n)) : Nat :=
  (clause.filter (fun lit => !lit.positive)).length

def trueLiterals {n : Nat} (clause : List (Literal n)) (w : Fin n → Bool) : Nat :=
  (clause.filter (fun lit => lit.eval w)).length

def row {n : Nat} (clause : List (Literal n)) : Row n :=
  ⟨fun i => total clause (fun lit => contribution lit i),(negatives clause : Int)-1⟩

theorem contribution_eval {n : Nat} (lit : Literal n) (w : Fin n → Bool) :
    dot (List.finRange n) (contribution lit) w = bit (!lit.positive)-bit (lit.eval w) := by
  rw [contribution,dot_point _ (List.nodup_finRange _) _ (List.mem_finRange _)]
  cases h : lit.positive <;> cases b : w lit.index <;> simp [Literal.eval,bit,h,b]

theorem row_eval {n : Nat} (clause : List (Literal n)) (w : Fin n → Bool) :
    (row clause).lhs w = (negatives clause : Int)-(trueLiterals clause w : Int) := by
  induction clause with
  | nil =>
    change dot (List.finRange n) (fun _ => 0) w = 0
    exact total_zero _ _ (by simp)
  | cons lit tail ih =>
    change dot (List.finRange n) (fun i => contribution lit i + (row tail).coefficient i) w = _
    rw [dot_add,contribution_eval,show dot (List.finRange n) (row tail).coefficient w = _ from ih]
    cases h : lit.positive <;> cases b : w lit.index <;>
      simp [negatives,trueLiterals,Literal.eval,bit,h,b,List.filter_cons] <;> omega

theorem row_iff {n : Nat} (clause : List (Literal n)) (w : Fin n → Bool) :
    (row clause).lhs w ≤ (row clause).rhs ↔ (clause.any (fun lit => lit.eval w)) = true := by
  have hit : 0 < trueLiterals clause w ↔ (clause.any (fun lit => lit.eval w)) = true := by
    simp only [trueLiterals,List.length_pos_iff_exists_mem,List.mem_filter,List.any_eq_true]
  rw [← hit,row_eval]
  change (negatives clause : Int)-(trueLiterals clause w : Int) ≤ (negatives clause : Int)-1 ↔ _
  omega

def output (p : CNF) : PseudoBooleanBridge.Instance :=
  upperView (pack p.n (p.clauses.map row))

theorem semantics (p : CNF) (w : Fin p.n → Bool) :
    p.Satisfied w ↔ PseudoBooleanBridge.accepts (output p) w := by
  apply Iff.trans ?_ (upper_iff _ _)
  apply Iff.trans ?_ (BinaryILP.accepts_iff (pack p.n (p.clauses.map row)) w).symm
  rw [PalomarBridge.satisfied_iff_all,List.all_eq_true]
  change (∀ c ∈ p.clauses, (c.any (fun lit => lit.eval w)) = true) ↔
    ∀ r ∈ p.clauses.map row, r.lhs w ≤ r.rhs
  constructor
  · intro h r member
    obtain ⟨c,seen,rfl⟩ := List.mem_map.mp member
    exact (row_iff c w).mpr (h c seen)
  · intro h c member
    exact (row_iff c w).mp (h _ (List.mem_map_of_mem member))

def sat : ParsimoniousReduction satProblem PseudoBooleanBridge.problem where
  map := output
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (semantics p)

def three : ParsimoniousReduction NumericRoutes.threeSatProblem PseudoBooleanBridge.problem where
  map p := output p.val
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (semantics p.val)

theorem row_count (p : CNF) : (output p).base.rows.length=p.clauses.length := by
  change (p.clauses.map row).length = p.clauses.length
  exact List.length_map _

theorem row_data {n : Nat} (clause : List (Literal n)) (i : Fin n) :
    (row clause).coefficient i =
      ((clause.filter (fun l => l.index == i && !l.positive)).length : Int) -
        ((clause.filter (fun l => l.index == i && l.positive)).length : Int) := by
  induction clause with
  | nil => rfl
  | cons l rest ih =>
    change contribution l i + (row rest).coefficient i = _
    rw [ih]
    by_cases h : i=l.index
    · subst i
      cases p : l.positive <;> simp [contribution,delta,p,List.filter_cons] <;> omega
    · have h' : (l.index == i) = false := by simp [Ne.symm h]
      simp [contribution,delta,h,h',List.filter_cons]

end NPFormal.ClausalPseudoBoolean
