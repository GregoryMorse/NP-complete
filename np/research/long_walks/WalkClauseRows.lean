import WalkDomains
import PathVerifierRows
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkClauseRows
open WalkPadding WalkWords WalkDomains GadgetSubstitution

abbrev Tests (g : WalkWords.Instance) (cyclic : Bool) := List (Signed (Fin (dimension g cyclic)))

def positions (n : Nat) (test : Fin n → Prop) [DecidablePred test] : List {i // test i} :=
  (List.finRange n).filterMap (fun i => if h : test i then some ⟨i,h⟩ else none)

theorem listed {n : Nat} {test : Fin n → Prop} [DecidablePred test] (i : {i // test i}) :
    i ∈ positions n test := by
  apply List.mem_filterMap.mpr
  exact ⟨i.val,List.mem_finRange i.val,by simp [i.property]⟩

def early (g : WalkWords.Instance) (cyclic : Bool) : Fin g.n → Prop := fun i => minimum g cyclic≤i.val

instance (g : WalkWords.Instance) (cyclic : Bool) : DecidablePred (early g cyclic) :=
  fun _ => inferInstanceAs (Decidable (_≤_))

def forwardPositions (g : WalkWords.Instance) (cyclic : Bool) : List {i : Fin (g.n-1) // minimum g cyclic≤i.val} :=
  positions (g.n-1) (fun i => minimum g cyclic≤i.val)

def suffixTests (g : WalkWords.Instance) (cyclic : Bool) : List (Tests g cyclic) :=
  (forwardPositions g cyclic).map fun i =>
    [endMark g cyclic (PathVerifierRows.left i.val) i.property,
      (endMark g cyclic (PathVerifierRows.right i.val) (by have := i.property; change minimum g cyclic≤i.val.val+1; omega)).neg]

def repeats (g : WalkWords.Instance) (cyclic : Bool) : List (Tests g cyclic) :=
  (PermutationMatrix.pairs g.n).flatMap (fun (i,j) => (List.finRange g.n).map (fun v =>
    [real g cyclic i v,real g cyclic j v]))

def stepTests (g : WalkWords.Instance) (cyclic : Bool) : List (Tests g cyclic) :=
  (List.finRange (g.n-1)).flatMap (fun i => (HamiltonianMatrix.forbidden g.adjacent).map (fun (a,b) =>
    [real g cyclic (PathVerifierRows.left i) a,real g cyclic (PathVerifierRows.right i) b]))

def headPos (g : WalkWords.Instance) (large : 2≤g.n) : Fin g.n := ⟨0,by omega⟩
def firstPos (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) : Fin g.n :=
  ⟨first cyclic,by cases cyclic <;> simp [first] <;> omega⟩

def rootTests (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) : List (Tests g cyclic) :=
  if cyclic then (positions g.n (fun i => 1≤i.val)).flatMap (fun i =>
    (PermutationMatrix.pairs g.n).map (fun (b,a) => [real g cyclic (headPos g large) a,real g cyclic i.val b])) else []

def eligible (g : WalkWords.Instance) (cyclic : Bool) (i : Fin g.n) : Prop :=
  minimum g cyclic≤i.val+1 ∧ orientationLength cyclic≤i.val+1

instance (g : WalkWords.Instance) (cyclic : Bool) : DecidablePred (eligible g cyclic) := by
  unfold eligible
  infer_instance

def tailTest (g : WalkWords.Instance) (cyclic : Bool) (i : Fin g.n) (terminal : eligible g cyclic i) : Tests g cyclic :=
  if next : i.val+1<g.n then [endMark g cyclic ⟨i.val+1,next⟩ terminal.1] else []

def reversal (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) (i : {j // eligible g cyclic j}) : List (Tests g cyclic) :=
  (PermutationMatrix.pairs g.n).map (fun (b,a) =>
    [real g cyclic (firstPos g cyclic large) a,real g cyclic i.val b]++tailTest g cyclic i.val i.property)

def closing (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) (i : {j // eligible g cyclic j}) : List (Tests g cyclic) :=
  if cyclic then (HamiltonianMatrix.forbidden (fun a b => g.adjacent b a)).map (fun (a,b) =>
    [real g cyclic (headPos g large) a,real g cyclic i.val b]++tailTest g cyclic i.val i.property) else []

def endings (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) : List (Tests g cyclic) :=
  (positions g.n (eligible g cyclic)).flatMap (fun i => reversal g cyclic large i ++ closing g cyclic large i)

def tests (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) : List (Tests g cyclic) :=
  suffixTests g cyclic ++ repeats g cyclic ++ stepTests g cyclic ++ rootTests g cyclic large ++ endings g cyclic large

def assertions (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) : Formula (Fin (dimension g cyclic)) :=
  (tests g cyclic large).map (List.map Signed.neg)

def TrueAll {g : WalkWords.Instance} {cyclic : Bool} (w : StructuralWord g cyclic) (ls : Tests g cyclic) : Prop :=
  ∀ l∈ls,l.eval ((bits g cyclic).encode w).val=true

def Excludes {g : WalkWords.Instance} {cyclic : Bool} (w : StructuralWord g cyclic) (ls : List (Tests g cyclic)) : Prop :=
  ∀ l∈ls,¬TrueAll w l

theorem excludes_append {g : WalkWords.Instance} {cyclic : Bool} (w : StructuralWord g cyclic) (xs ys : List (Tests g cyclic)) :
    Excludes w (xs++ys) ↔ Excludes w xs ∧ Excludes w ys := by
  simp [Excludes,List.mem_append,or_imp,forall_and]

theorem actual_clause {n : Nat} (w : Fin n → Bool) (ls : List (Signed (Fin n))) :
    rowTruth .cnf ((ls.map Signed.neg).map (fun l => l.eval w))=true ↔ ¬(∀ l∈ls,l.eval w=true) := by
  have inv (l : Signed (Fin n)) : l.neg.eval w= !(l.eval w) := by cases l with | mk v p => cases p <;> simp [Signed.neg,Signed.eval]
  simp only [rowTruth,List.map_map,Function.comp_def,inv,List.any_map,List.any_eq_true,id_eq,Bool.not_eq_true]
  constructor
  · rintro ⟨l,member,off⟩ all
    rw [all l member] at off
    contradiction
  · intro no
    classical
    by_cases has : ∃ l∈ls,l.eval w=false
    · obtain ⟨l,h,bit⟩ := has
      exact ⟨l,h,by rw [bit]; rfl⟩
    · exact False.elim (no (fun l h => by
        cases bit : l.eval w
        · exact False.elim (has ⟨l,h,bit⟩)
        · rfl))

theorem assertions_check (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) (w : StructuralWord g cyclic) :
    evaluate .cnf (assertions g cyclic large) ((bits g cyclic).encode w).val=true ↔ Excludes w (tests g cyclic large) := by
  simp only [assertions,evaluate,List.all_map,List.all_eq_true,Function.comp_def,actual_clause,Excludes,TrueAll]

theorem true_two {g : WalkWords.Instance} {cyclic : Bool} (w : StructuralWord g cyclic)
    (a b : Signed (Fin (dimension g cyclic))) (tail : Tests g cyclic) :
    TrueAll w ([a,b]++tail) ↔ a.eval ((bits g cyclic).encode w).val=true ∧
      b.eval ((bits g cyclic).encode w).val=true ∧ TrueAll w tail := by
  simp [TrueAll,List.mem_cons,or_imp,forall_and]

theorem true_pair {g : WalkWords.Instance} {cyclic : Bool} (w : StructuralWord g cyclic)
    (a b : Signed (Fin (dimension g cyclic))) : TrueAll w [a,b] ↔
      a.eval ((bits g cyclic).encode w).val=true ∧ b.eval ((bits g cyclic).encode w).val=true := by
  simp [TrueAll]

theorem matches_real {g : WalkWords.Instance} {cyclic : Bool} (w : StructuralWord g cyclic)
    (i : Fin g.n) (live : Present w.val i) : w.val i=(get w.val i live).castSucc := (get_value w.val i live).symm

theorem live_of_match {n : Nat} {w : Word n} (i v : Fin n) (eq : w i=v.castSucc) : Present w i := by
  intro bad
  have values := congrArg Fin.val (eq.symm.trans bad)
  simp only [Fin.val_castSucc,Fin.val_last] at values
  exact Nat.ne_of_lt v.isLt values

theorem get_of_match {n : Nat} {w : Word n} (i v : Fin n) (eq : w i=v.castSucc) :
    get w i (live_of_match i v eq)=v := Fin.ext (congrArg (fun x : Fin (n+1) => x.val) eq)

theorem tail_iff (g : WalkWords.Instance) (cyclic : Bool) (w : StructuralWord g cyclic) (i : Fin g.n)
    (terminal : eligible g cyclic i) : TrueAll w (tailTest g cyclic i terminal) ↔
      ∀ j : Fin g.n,j.val=i.val+1 → ¬Present w.val j := by
  unfold tailTest
  split
  · rename_i next
    constructor
    · intro yes j after
      have equals : j=(⟨i.val+1,next⟩ : Fin g.n) := Fin.ext after
      subst j
      exact (read_end g cyclic w _ terminal.1).mp (yes _ List.mem_cons_self)
    · intro ends l found
      obtain rfl := List.mem_singleton.mp found
      exact (read_end g cyclic w _ terminal.1).mpr (ends _ rfl)
  · rename_i last
    constructor
    · intro _ j after
      exact False.elim (last (after ▸ j.isLt))
    · intro _ l found
      exact False.elim (List.not_mem_nil found)

end NPFormal.WalkClauseRows
