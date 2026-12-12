import PartitionPrefix
import ValuePrecedenceCircuit
import DeletionBinaryBudget
import DeletionInlinePrefix
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionBinaryPlan
open GadgetSubstitution CliquePartitionWords PartitionDomains PartitionPrefix
open DeletionLogic DeletionUnaryBudget DeletionInlinePrefix ValuePrecedenceCircuit
open WordCircuits (value)

def assertRow {n : Nat} (s : State n) (narrow : Bool) (row : List (Wire s.N)) :
    ResultGuard s (rowValue s row) := by
  let r := assertions s narrow (DeletionClauseLogic.normalize s.zero [row])
  refine ⟨r.state,r.keeps,?_⟩
  intro w
  rw [r.truth,DeletionClauseLogic.normalized_truth _ _ _ (s.zero_eval w)]
  simp [rowValue,evaluate,rowTruth,List.any_map,Function.comp_def]

def each {A : Type} {n : Nat} {test : A → (Fin n → Bool) → Bool}
    (step : ∀ (s : State n) a,ResultGuard s (test a)) (s : State n) (xs : List A) :
    ResultGuard s (fun w => xs.all (fun a => test a w)) :=
  match xs with
  | [] => ⟨s,Keeps.same s,fun _ => by simp⟩
  | a::rest => by
    let first := step s a
    let finish := each step first.state rest
    exact ⟨finish.state,first.keeps.trans finish.keeps,fun w => by rw [finish.truth,first.truth]; simp [Bool.and_assoc]⟩

def rawWires {n : Nat} (k : Nat) (s : State (total n k)) (i : Fin n) : List (Wire s.N) :=
  (List.finRange (fields k i)).map (fun j => input s (rowIndex k i j))

theorem raw_reads {n : Nat} (k : Nat) (s : State (total n k)) (i : Fin n) (w : Fin (total n k) → Bool) :
    readList s (rawWires k s i) w=List.ofFn (readRow k w i) := by
  simp [rawWires,readList,List.map_map,Function.comp_def,input_values,List.finRange,List.map_ofFn,readRow]
  rfl

theorem raw_value {n : Nat} (k : Nat) (s : State (total n k)) (i : Fin n) (w : Fin (total n k) → Bool) :
    value (readList s (rawWires k s i) w)=rawWord k w i := by
  rw [raw_reads,DeletionBinaryBudget.encode_ofFn]
  rfl

def padded {n : Nat} (k : Nat) (s : State (total n k)) (i : Fin n) : List (Wire s.N) :=
  rawWires k s i ++ List.replicate (bits k-fields k i) s.zero

theorem field_fits {n : Nat} (k : Nat) (i : Fin n) : fields k i≤bits k :=
  bits_minimal _ _ (Nat.le_trans (Nat.min_le_right _ _) (fits k))

theorem padded_length {n : Nat} (k : Nat) (s : State (total n k)) (i : Fin n) :
    (padded k s i).length=bits k := by
  simp [padded,rawWires,Nat.add_sub_of_le (field_fits k i)]

theorem padded_value {n : Nat} (k : Nat) (s : State (total n k)) (i : Fin n) (w : Fin (total n k) → Bool) :
    value (readList s (padded k s i) w)=rawWord k w i := by
  rw [←raw_value k s i w]
  simp [padded,readList,s.zero_eval w,ValuePrecedenceBits.value_append_zeros]

def domainGuard {n : Nat} (k : Nat) (positive : 0<k) (narrow : Bool)
    (s : State (total n k)) (i : Fin n) : ResultGuard s (fun w => decide (rawWord k w i<labels k i)) := by
  let word := rawWires k s i
  let r := assertions s narrow (DeletionBinaryBudget.comparison s word (labels k i-1))
  have dpositive : 0<labels k i := Nat.lt_min.mpr ⟨Nat.zero_lt_succ _,positive⟩
  have width : word.length=fields k i := by simp [word,rawWires]
  have small : labels k i-1<2^word.length := by
    rw [width]
    have fit : labels k i≤2^fields k i := fits (labels k i)
    omega
  refine ⟨r.state,r.keeps,?_⟩
  intro w
  rw [r.truth]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [DeletionBinaryBudget.comparison_truth _ _ _ small,raw_value,decide_eq_true_eq]
  omega

def prefixGuard {n : Nat} (k : Nat) (s : State (total n k)) (narrow : Bool)
    (rail : List (Wire s.N)) (width : rail.length=bits k) (i : Fin n) :
    ResultGuard s (fun w => decide (rawWord k w i≤value (readList s rail w)+1)) := by
  let inc := bumpWires s rail s.zero.neg
  let left := padded k inc.state i ++ [inc.state.zero]
  have incWidth : inc.bits.length=bits k+1 := by
    have h := congrArg List.length (inc.reads (fun _ => false))
    simpa [readList,ValuePrecedenceBits.bump_width,width] using h
  let cmp := lessEqual inc.state left inc.bits (by simp [incWidth,left,padded_length])
  let a := assertRow cmp.state narrow [cmp.bit]
  refine ⟨a.state,(inc.keep.trans cmp.kept).trans a.keeps,?_⟩
  intro w
  rw [a.truth,cmp.guard_eq,inc.preflight]
  congr 1
  simp only [rowValue,List.any_cons,List.any_nil,Bool.or_false,cmp.bit_correct,inc.reads,left]
  change decide (value (readList inc.state (padded k inc.state i++[inc.state.zero]) w)≤_) = _
  have padRead : readList inc.state (padded k inc.state i++[inc.state.zero]) w=
      readList inc.state (padded k inc.state i) w++[false] := by simp [readList,inc.state.zero_eval w]
  rw [padRead,ValuePrecedenceBits.value_append_zero,padded_value,ValuePrecedenceBits.bump_value]
  simp [s.zero_eval w]

def activeChecks {n : Nat} (k j : Nat) (w : Fin (total n k) → Bool) : Prop :=
  ∀ i : Fin n,j≤i.val → rawWord k w i≤prefixMaximum (rawWord k w) i.val+1

instance {n : Nat} (k j : Nat) (w : Fin (total n k) → Bool) : Decidable (activeChecks k j w) := by
  unfold activeChecks
  infer_instance

theorem active_next {n : Nat} (k j : Nat) (h : j<n) (w : Fin (total n k) → Bool) :
    activeChecks k j w ↔
      rawWord k w ⟨j,h⟩≤prefixMaximum (rawWord k w) j+1 ∧ activeChecks k (j+1) w := by
  constructor
  · intro good
    exact ⟨good ⟨j,h⟩ (Nat.le_refl _),fun i lower => good i (by omega)⟩
  · rintro ⟨head,tail⟩ i lower
    by_cases same : i.val=j
    · have eq : i=⟨j,h⟩ := Fin.ext same
      subst i
      exact head
    · exact tail i (by omega)

def runPrefix {n : Nat} (k : Nat) (narrow : Bool) (s : State (total n k)) (j : Nat)
    (rail : List (Wire s.N)) (width : rail.length=bits k)
    (law : ∀ w,value (readList s rail w)=prefixMaximum (rawWord k w) j) :
    ResultGuard s (fun w => decide (activeChecks k j w)) := by
  by_cases live : j<n
  · let i : Fin n := ⟨j,live⟩
    let guard := prefixGuard k s narrow rail width i
    have step_truth (w : Fin (total n k) → Bool) :
        guard.state.valid w=(s.valid w && decide (rawWord k w i≤prefixMaximum (rawWord k w) j+1)) := by
      rw [guard.truth,law]
    by_cases more : j+1<n
    · let g := maximum guard.state (rail.map guard.keeps.wire) (padded k guard.state i)
        (by simp [width,padded_length])
      have updated (w : Fin (total n k) → Bool) :
          value (readList g.state g.bits w)=prefixMaximum (rawWord k w) (j+1) := by
        rw [g.reads,readList_carry,law,padded_value,prefixMaximum,dite_eq_left live]
      let out := runPrefix k narrow g.state (j+1) g.bits (by simpa [width] using g.width) updated
      refine ⟨out.state,(guard.keeps.trans g.keep).trans out.keeps,?_⟩
      intro w
      rw [out.truth,g.guard_eq,step_truth,Bool.and_assoc]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp [active_next k j live w,i]
    · refine ⟨guard.state,guard.keeps,?_⟩
      intro w
      rw [step_truth]
      congr 1
      have empty : activeChecks k (j+1) w := fun i low => by have fit := i.isLt; omega
      simp [active_next k j live w,empty,i]
  · refine ⟨s,Keeps.same s,?_⟩
    intro w
    have empty : activeChecks k j w := fun i low => by have fit := i.isLt; omega
    simp [empty]
termination_by n-j
decreasing_by omega

def initialPrefix {n : Nat} (k : Nat) (narrow : Bool) (s : State (total n k)) :
    ResultGuard s (fun w => decide (activeChecks k 1 w)) :=
  runPrefix k narrow s 1 (List.replicate (bits k) s.zero) (by simp) (fun w => by
    have firstZero (h : 0<n) : rawWord k w ⟨0,h⟩=0 := by
      have fit := BitCodes.encode_lt (fields k (⟨0,h⟩ : Fin n)) (readRow k w ⟨0,h⟩)
      have width : fields k (⟨0,h⟩ : Fin n)=0 := by simp [fields,labels,bits,Nat.min_le_left]
      change rawWord k w ⟨0,h⟩<2^(fields k (⟨0,h⟩ : Fin n)) at fit
      rw [width,Nat.pow_zero] at fit
      omega
    simp [prefixMaximum,readList,s.zero_eval w,firstZero]
    exact ValuePrecedenceBits.value_append_zeros [] (bits k))

def nonedges (g : SymmetricGraphs.Instance) : List (Fin g.n × Fin g.n) :=
  ((List.finRange g.n).flatMap (fun i => (List.finRange g.n).map (fun j => (i,j)))).filter
    (fun p => decide (p.1.val<p.2.val) && !g.adjacent p.1 p.2)

theorem mem_nonedges (g : SymmetricGraphs.Instance) (a b : Fin g.n) :
    (a,b)∈nonedges g ↔ a.val<b.val ∧ g.adjacent a b=false := by
  simp [nonedges,List.mem_flatMap,List.mem_map]

def pairGuard {n : Nat} (k : Nat) (narrow : Bool) (s : State (total n k)) (p : Fin n × Fin n) :
    ResultGuard s (fun w => decide (rawWord k w p.1≠rawWord k w p.2)) := by
  let x := padded k s p.1
  let y := padded k s p.2
  let diff := differences s x y
  let out := assertRow diff.state narrow diff.bits
  refine ⟨out.state,diff.keep.trans out.keeps,?_⟩
  intro w
  rw [out.truth,diff.preflight]
  congr 1
  have row : rowValue diff.state diff.bits w=(readList diff.state diff.bits w).any id := by
    simp [rowValue,readList,List.any_map,Function.comp_def]
  have width : (readList s x w).length=(readList s y w).length := by simp [x,y,readList,padded_length]
  apply Bool.eq_iff_iff.mpr
  rw [row,diff.reads,ValuePrecedenceBits.different _ _ width,decide_eq_true_eq]
  constructor
  · intro distinct eq
    apply distinct
    apply ValuePrecedenceBits.value_injective _ _ width
    simpa [x,y,padded_value] using eq
  · intro distinct eq
    exact distinct (by simpa [x,y,padded_value] using congrArg value eq)

theorem compatibility (g : SymmetricGraphs.Instance) (w : Word g.n) :
    (∀ p∈nonedges g,w p.1≠w p.2) ↔ Compatible g w := by
  constructor
  · intro checked a b order equal
    cases edge : g.adjacent a b
    · exact False.elim (checked (a,b) ((mem_nonedges g a b).mpr ⟨order,edge⟩) equal)
    · rfl
  · rintro valid ⟨a,b⟩ member equal
    obtain ⟨prior,missing⟩ := (mem_nonedges g a b).mp member
    rw [valid a b prior equal] at missing
    contradiction

def compile (p : CliquePartitionWords.Instance) (k : Nat) (positive : 0<k) (narrow : Bool) :
    ResultGuard (init (total p.graph.n k)) (fun w => decide
      (∀ i,rawWord k w i<labels k i) && decide (activeChecks k 1 w) &&
      (nonedges p.graph).all (fun ab => decide (rawWord k w ab.1≠rawWord k w ab.2))) := by
  let s := init (total p.graph.n k)
  let d := each (domainGuard k positive narrow) s (List.finRange p.graph.n)
  let g := initialPrefix k narrow d.state
  let e := each (pairGuard k narrow) g.state (nonedges p.graph)
  refine ⟨e.state,(d.keeps.trans g.keeps).trans e.keeps,?_⟩
  intro w
  rw [e.truth,g.truth,d.truth]
  have domains : (List.finRange p.graph.n).all (fun i => decide (rawWord k w i<labels k i)) =
      decide (∀ i,rawWord k w i<labels k i) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true]
  rw [domains]
  simp only [Bool.and_assoc]
  rfl

theorem valid (p : CliquePartitionWords.Instance) (k : Nat) (positive : 0<k) (narrow : Bool)
    (w : Fin (total p.graph.n k) → Bool) :
    (compile p k positive narrow).state.valid w=true ↔ RawValid p k w := by
  rw [(compile p k positive narrow).truth,DeletionBinaryBudget.initial_valid,Bool.true_and]
  simp only [RawValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  rw [and_assoc]
  exact and_congr Iff.rfl (and_congr (Iff.rfl : activeChecks k 1 w ↔ PrefixChecks (rawWord k w))
    (compatibility p.graph (rawWord k w)))

end NPFormal.PartitionBinaryPlan
