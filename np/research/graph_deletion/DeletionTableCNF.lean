import TightCoverCNF
import NPFormal.CSP.BooleanTables
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionTableCNF
open BooleanTables

/-- The order is the Boolean Cartesian product used by the reverse emitter. -/
def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (patterns k).map (false :: ·) ++ (patterns k).map (true :: ·)

theorem pattern_mem (k : Nat) (w : List Bool) : w∈patterns k ↔ w.length=k := by
  induction k generalizing w with
  | zero => cases w <;> simp [patterns]
  | succ k ih =>
    cases w with
    | nil => simp [patterns,List.mem_map]
    | cons b rest => cases b <;> simp [patterns,List.mem_map,ih]

theorem patterns_nodup (k : Nat) : (patterns k).Nodup := by
  induction k with
  | zero => simp [patterns]
  | succ k ih =>
    unfold patterns
    apply List.pairwise_append.mpr
    refine ⟨ih.map _ (by simp),ih.map _ (by simp),?_⟩
    intro a ha b hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    simp

theorem patterns_count (k : Nat) : (patterns k).length=2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [patterns,ih,Nat.pow_succ,Nat.mul_two]

def missing {n : Nat} (t : Table (Fin n)) : List (List Bool) :=
  (patterns t.scope.length).filter (fun pat => decide (pat∉t.rows))

def complement {n : Nat} (scope : List (Fin n)) (pat : List Bool) : List (Literal n) :=
  (scope.zip pat).map (fun (i,b) => ⟨i,!b⟩)

theorem complement_width {n : Nat} (scope : List (Fin n)) (pat : List Bool) (fits : pat.length=scope.length) :
    (complement scope pat).length=scope.length := by
  simp [complement,List.length_zip,fits]

theorem complement_rejects {n : Nat} (scope : List (Fin n)) (a : Fin n → Bool) (pat : List Bool)
    (fits : pat.length=scope.length) :
    (complement scope pat).any (fun l => l.eval a) = false ↔ scope.map a=pat := by
  induction scope generalizing pat with
  | nil =>
    have empty : pat=[] := List.length_eq_zero_iff.mp fits
    simp [complement,empty]
  | cons i rest ih =>
    cases pat with
    | nil => simp at fits
    | cons head tail =>
      have ht : tail.length=rest.length := Nat.succ.inj fits
      change ((Literal.eval ⟨i,!head⟩ a ||
        (complement rest tail).any (fun l => l.eval a))=false ↔ a i :: rest.map a=head::tail)
      rw [Bool.or_eq_false_iff,ih tail ht,List.cons.injEq]
      cases head <;> cases val : a i <;> simp [Literal.eval,val]

def clauses {n : Nat} (ts : List (Table (Fin n))) : List (List (Literal n)) :=
  ts.flatMap (fun t => (missing t).map (complement t.scope))

def output (n : Nat) (ts : List (Table (Fin n))) : CNF := ⟨n,clauses ts⟩

theorem output_holds {n : Nat} (ts : List (Table (Fin n))) (a : Fin n → Bool) :
    (output n ts).Satisfied a ↔ accepts ts a := by
  have checked := PalomarBridge.satisfied_iff_all (output n ts) a
  change _ ↔ (clauses ts).all (fun row => row.any (fun l => l.eval a))=true at checked
  rw [checked,List.all_eq_true]
  constructor
  · intro formula t member
    let pat := t.scope.map a
    change pat ∈ t.rows
    by_cases present : pat∈t.rows
    · exact present
    exfalso
    have size : pat.length=t.scope.length := List.length_map _
    have miss : pat∈missing t := List.mem_filter.mpr
      ⟨(pattern_mem _ _).mpr size,decide_eq_true present⟩
    have clause : complement t.scope pat ∈ clauses ts :=
      List.mem_flatMap.mpr ⟨t,member,List.mem_map.mpr ⟨pat,miss,rfl⟩⟩
    have fails := (complement_rejects t.scope a pat size).mpr rfl
    have accepted := formula _ clause
    rw [fails] at accepted
    exact Bool.false_ne_true accepted
  · intro allowed row member
    obtain ⟨t,found,inside⟩ := List.mem_flatMap.mp member
    obtain ⟨pat,miss,rfl⟩ := List.mem_map.mp inside
    have filtered := List.mem_filter.mp miss
    cases any : (complement t.scope pat).any (fun l => l.eval a) with
    | true => rfl
    | false =>
      have same := (complement_rejects t.scope a pat ((pattern_mem _ _).mp filtered.1)).mp any
      exact False.elim (of_decide_eq_true filtered.2 (same ▸ allowed t found))

theorem missing_count {n : Nat} (t : Table (Fin n)) (unique : t.rows.Nodup)
    (widths : ∀ pat∈t.rows,pat.length=t.scope.length) :
    (missing t).length=2^t.scope.length-t.rows.length := by
  let present := (patterns t.scope.length).filter (fun row => decide (row∈t.rows))
  have ofRows : t.rows ⊆ present := fun pat found => List.mem_filter.mpr
    ⟨(pattern_mem _ _).mpr (widths pat found),decide_eq_true found⟩
  have toRows : present ⊆ t.rows := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have distinct : present.Nodup := (patterns_nodup _).filter _
  have exactCount : present.length=t.rows.length := Nat.le_antisymm
    (distinct.length_le_of_subset toRows) (unique.length_le_of_subset ofRows)
  have split := List.length_eq_countP_add_countP (fun row => decide (row∈t.rows)) (l:=patterns t.scope.length)
  simp only [List.countP_eq_length_filter] at split
  rw [patterns_count] at split
  have agree : (fun row => decide (¬decide (row∈t.rows)=true))=(fun row => decide (row∉t.rows)) := by
    funext row
    by_cases h : row∈t.rows <;> simp [h]
  rw [agree] at split
  change 2^t.scope.length=present.length+(missing t).length at split
  omega

theorem row_lengths {n : Nat} (ts : List (Table (Fin n))) :
    (clauses ts).map List.length =
      ts.flatMap (fun t => List.replicate (missing t).length t.scope.length) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    unfold clauses at ih ⊢
    simp only [List.flatMap_cons,List.map_append,ih,List.map_map,Function.comp_def,List.append_cancel_right_eq]
    have lengths : ∀ pat∈missing t,(complement t.scope pat).length=t.scope.length := fun pat found =>
      complement_width t.scope pat ((pattern_mem _ _).mp (List.mem_filter.mp found).1)
    rw [List.map_congr_left lengths,List.map_const']

theorem costs {n : Nat} (ts : List (Table (Fin n))) :
    (output n ts).n=n ∧
    (output n ts).clauses.length=(ts.map (fun t => (missing t).length)).sum ∧
    ((output n ts).clauses.map List.length).sum=(ts.map (fun t => (missing t).length*t.scope.length)).sum := by
  refine ⟨rfl,?_,?_⟩
  · change (clauses ts).length=_
    simp [clauses,List.length_flatMap,Function.comp_def]
  · change ((clauses ts).map List.length).sum=_
    rw [row_lengths]
    induction ts with
    | nil => rfl
    | cons t rest ih => simp [List.sum_replicate_nat,ih]

theorem max_width {n : Nat} (ts : List (Table (Fin n))) :
    TightCoverCNF.width (output n ts)=
      (ts.map (fun t => if (missing t).isEmpty then 0 else t.scope.length)).foldr max 0 := by
  unfold TightCoverCNF.width
  change ((clauses ts).map List.length).foldr max 0=_
  rw [row_lengths]
  have repeatWidth (amount k : Nat) :
      (List.replicate amount k).foldr max 0=if amount=0 then 0 else k := by
    induction amount with
    | zero => rfl
    | succ a ih => by_cases no : a=0 <;> simp [List.replicate_succ,ih,no]
  have appended (a b : List Nat) :
      (a++b).foldr max 0=max (a.foldr max 0) (b.foldr max 0) := by
    induction a with
    | nil => simp
    | cons k rest ih => simp [ih]
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rw [List.flatMap_cons,appended,repeatWidth,ih]
    simp [List.isEmpty_iff_length_eq_zero]

theorem narrow {n : Nat} (ts : List (Table (Fin n))) (small : ∀ t∈ts,t.scope.length≤3) :
    ∀ c∈(output n ts).clauses,c.length≤3 := by
  intro row found
  obtain ⟨t,member,inside⟩ := List.mem_flatMap.mp found
  obtain ⟨pat,miss,rfl⟩ := List.mem_map.mp inside
  change (complement t.scope pat).length≤3
  rw [complement_width t.scope pat ((pattern_mem _ _).mp (List.mem_filter.mp miss).1)]
  exact small t member

def witnesses {n : Nat} (ts : List (Table (Fin n))) :
    WitnessEquiv {a // accepts ts a} (Solutions satProblem (output n ts)) :=
  (WitnessEquiv.refl _).restrict _ _ (fun a => (output_holds ts a).symm)

end NPFormal.DeletionTableCNF
