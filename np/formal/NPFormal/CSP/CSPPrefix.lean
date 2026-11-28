import NPFormal.TypedCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CSPPrefix
open Complexity.SAT FlatCompiler

/-! The actual C06 schedule emits a Boolean table for each OR gate and one
    final assertion of arity at most two. A false sentinel connects its
    trace to the existing exact prefix laws without allocating a variable. -/
inductive Constraint where
  | gate (a b : Complexity.SAT.Literal) (z : Nat)
  | assertion (row : Clause)

def valid (w : Assignment) : Constraint → Bool
  | .gate a b z => w z == (evalLiteral w a || evalLiteral w b)
  | .assertion row => evalClause w row

def scope : Constraint → List Nat
  | .gate a b z => [a.var,b.var,z]
  | .assertion row => row.map Complexity.SAT.Literal.var

def Below (n : Nat) (row : Constraint) : Prop := ∀ i∈scope row,i<n

def extraTwo (row : Clause) : Nat := row.length-2

def helpers (rows : Complexity.SAT.CNF) : Nat := (rows.map extraTwo).sum

def clausePlan (start : Nat) (row : Clause) : List Constraint :=
  match row with
  | a::b::c::tail => .gate a b start :: clausePlan (start+1) (positive start::c::tail)
  | _ => [.assertion row]
termination_by row.length
decreasing_by simp_all <;> omega

def emit (start : Nat) : Complexity.SAT.CNF → List Constraint
  | [] => []
  | row::tail => clausePlan start row ++ emit (start+extraTwo row) tail

def pad (sentinel : Nat) (row : Clause) : Clause := row++[positive sentinel]

theorem padded_extra (sentinel : Nat) (row : Clause) :
    FlatCompiler.extra (pad sentinel row)=extraTwo row := by
  simp only [FlatCompiler.extra,pad,List.length_append,List.length_cons,List.length_nil,extraTwo]
  omega

theorem padded_helpers (sentinel : Nat) (rows : Complexity.SAT.CNF) :
    auxiliaries (rows.map (pad sentinel))=helpers rows := by
  simp only [auxiliaries,helpers,List.map_map,Function.comp_def,padded_extra]

private theorem gate_truth (a b z : Bool) :
    (z==(a||b))=((a||b||(!z))&&((!a)||z)&&((!b)||z)) := by
  cases a <;> cases b <;> cases z <;> decide

theorem pad_clause (sentinel : Nat) (row : Clause) (w : Assignment) (zero : w sentinel=false) :
    evalClause w (pad sentinel row)=evalClause w row := by
  simp [evalClause,pad,List.any_append,zero]

theorem clause_semantics (w : Assignment) (sentinel : Nat) (zero : w sentinel=false)
    (start : Nat) (row : Clause) :
    (clausePlan start row).all (valid w)=evalCNF w (FlatCompiler.clause start (pad sentinel row)) := by
  match row with
  | [] => simp [clausePlan,valid,pad,FlatCompiler.clause,evalCNF,evalClause,zero]
  | [a] => simp [clausePlan,valid,pad,FlatCompiler.clause,evalCNF,evalClause,zero]
  | [a,b] => simp [clausePlan,valid,pad,FlatCompiler.clause,evalCNF,evalClause,zero]
  | a::b::c::tail =>
    have tailProof := clause_semantics w sentinel zero (start+1) (positive start::c::tail)
    have lhs : clausePlan start (a::b::c::tail)=.gate a b start::
        clausePlan (start+1) (positive start::c::tail) := by rw [clausePlan]
    have rhs : FlatCompiler.clause start (pad sentinel (a::b::c::tail))=
        [a,b,negative (positive start)]::[negative a,positive start]::[negative b,positive start]::
          FlatCompiler.clause (start+1) (pad sentinel (positive start::c::tail)) := by
      cases tail <;> simp only [pad,List.cons_append,List.nil_append] <;> rw [FlatCompiler.clause]
    rw [lhs,rhs]
    simp only [List.all_cons,valid,tailProof,evalCNF_cons,evalClause,List.any_cons,List.any_nil,
      Bool.or_false,eval_positive,eval_negative,gate_truth,Bool.and_assoc,Bool.or_assoc]
termination_by row.length
decreasing_by simp_all <;> omega

theorem semantics (w : Assignment) (sentinel : Nat) (zero : w sentinel=false)
    (start : Nat) (rows : Complexity.SAT.CNF) :
    (emit start rows).all (valid w)=evalCNF w (FlatCompiler.formula start (rows.map (pad sentinel))) := by
  induction rows generalizing start with
  | nil => rfl
  | cons row tail ih =>
    simp only [emit,List.all_append,clause_semantics w sentinel zero,List.map_cons,FlatCompiler.formula,
      evalCNF_append,padded_extra,ih]

theorem clause_count (start : Nat) (row : Clause) : (clausePlan start row).length=1+extraTwo row := by
  match row with
  | [] => simp [clausePlan,extraTwo]
  | [a] => simp [clausePlan,extraTwo]
  | [a,b] => simp [clausePlan,extraTwo]
  | a::b::c::tail =>
    have count := clause_count (start+1) (positive start::c::tail)
    simp only [clausePlan,List.length_cons,extraTwo] at count ⊢
    omega
termination_by row.length
decreasing_by simp_all <;> omega

theorem parameters (start : Nat) (rows : Complexity.SAT.CNF) :
    (emit start rows).length=rows.length+helpers rows := by
  induction rows generalizing start with
  | nil => rfl
  | cons row tail ih =>
    simp only [emit,List.length_append,clause_count,ih,helpers,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem clause_bounds (start : Nat) (row : Clause)
    (bounded : ∀ l∈row,l.var<start) :
    ∀ entry∈clausePlan start row,Below (start+extraTwo row) entry ∧ (scope entry).length≤3 := by
  match row with
  | [] =>
    intro entry found
    simp only [clausePlan] at found
    have same := List.mem_singleton.mp found
    subst entry
    simp [scope,Below]
  | [a] =>
    intro entry found
    simp only [clausePlan] at found
    have same := List.mem_singleton.mp found
    subst entry
    simpa [scope,Below,extraTwo] using bounded a (by simp)
  | [a,b] =>
    intro entry found
    simp only [clausePlan] at found
    have same := List.mem_singleton.mp found
    subst entry
    have ha := bounded a (by simp)
    have hb := bounded b (by simp)
    simp [scope,Below,extraTwo,ha,hb]
  | a::b::c::tail =>
    intro entry found
    have used : 0<extraTwo (a::b::c::tail) := by simp [extraTwo]
    have nextBound (lit : Complexity.SAT.Literal) (member : lit∈positive start::c::tail) : lit.var<start+1 := by
      rcases List.mem_cons.mp member with rfl|more
      · simp [positive]
      · exact Nat.lt_succ_of_lt (bounded lit (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ more)))
    rw [clausePlan] at found
    rcases List.mem_cons.mp found with rfl|later
    · have ha := bounded a (by simp)
      have hb := bounded b (by simp)
      have hc : start<start+extraTwo (a::b::c::tail) := by omega
      simp [scope,Below,show a.var<start+extraTwo (a::b::c::tail) by omega,
        show b.var<start+extraTwo (a::b::c::tail) by omega,hc]
    · have next := clause_bounds (start+1) (positive start::c::tail) nextBound _ later
      have same : start+1+extraTwo (positive start::c::tail)=start+extraTwo (a::b::c::tail) := by
        simp only [extraTwo,List.length_cons]
        omega
      simpa only [same] using next
termination_by row.length
decreasing_by simp_all <;> omega

theorem bounds (start : Nat) (rows : Complexity.SAT.CNF) (original : FlatCompiler.Below start rows) :
    ∀ entry∈emit start rows,Below (start+helpers rows) entry ∧ (scope entry).length≤3 := by
  induction rows generalizing start with
  | nil => simp [emit]
  | cons row tail ih =>
    intro entry found
    rw [emit] at found
    have total : helpers (row::tail)=extraTwo row+helpers tail := rfl
    rcases List.mem_append.mp found with head|later
    · obtain ⟨first,narrow⟩ := clause_bounds start row (fun lit hm => original row List.mem_cons_self lit hm) _ head
      refine ⟨fun i hi => ?_,narrow⟩
      have value := first i hi
      omega
    · have old : FlatCompiler.Below (start+extraTwo row) tail := fun row member lit hit =>
        Nat.lt_of_lt_of_le (original row (List.mem_cons_of_mem _ member) lit hit) (Nat.le_add_right _ _)
      simpa only [total,Nat.add_assoc] using ih _ old entry later

def output (f : NPFormal.CNF) : Nat × List Constraint :=
  (f.n+helpers (PalomarBridge.formula f),emit f.n (PalomarBridge.formula f))

def problem : Problem where
  Instance := Nat × List Constraint
  Witness p := Fin p.1 → Bool
  valid p w := p.2.all (CSPPrefix.valid (PalomarBridge.extend w))=true

theorem padded_source (s : Nat) (rows : Complexity.SAT.CNF) (w : Assignment) (zero : w s=false) :
    evalCNF w (rows.map (pad s))=evalCNF w rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih => simp only [List.map_cons,evalCNF_cons,pad_clause s _ w zero,ih]

def paddedFormula (f : NPFormal.CNF) : Complexity.SAT.CNF :=
  (PalomarBridge.formula f).map (pad (output f).1)

theorem budget (f : NPFormal.CNF) :
    auxiliaries (paddedFormula f)=helpers (PalomarBridge.formula f) :=
  padded_helpers _ _

theorem sentinel_false {N : Nat} (w : Fin N → Bool) : PalomarBridge.extend w N=false := by
  simp [PalomarBridge.extend]

theorem prefix_congr (f : NPFormal.CNF) (a b : Assignment)
    (first : a (output f).1=false) (second : b (output f).1=false)
    (fixed : ∀ i,i<f.n → a i=b i) : prefixes a (paddedFormula f)=prefixes b (paddedFormula f) := by
  unfold paddedFormula prefixes
  simp only [List.flatMap_def,List.map_map,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro row found
  have values : row.map (evalLiteral a)=row.map (evalLiteral b) := by
    apply List.map_congr_left
    intro lit member
    simp only [evalLiteral,fixed lit.var (input_below f row found lit member)]
  simp only [pad,List.map_append,List.map_cons,List.map_nil,eval_positive,first,second,values]

def decode (f : NPFormal.CNF) (w : Fin (output f).1 → Bool) : Fin f.n → Bool :=
  PalomarBridge.restrict f.n (PalomarBridge.extend w)

def encoding (f : NPFormal.CNF) (a : Fin f.n → Bool) : Fin (output f).1 → Bool :=
  let original := PalomarBridge.extend a
  fun i => extendAt original f.n (prefixes original (paddedFormula f)) i.val

theorem decode_encode (f : NPFormal.CNF) (a : Fin f.n → Bool) : decode f (encoding f a)=a := by
  funext i
  have hi : i.val<(output f).1 := by simp only [output]; omega
  simp [decode,PalomarBridge.restrict,PalomarBridge.extend,encoding,extendAt,hi,i.isLt]

theorem characterization (f : NPFormal.CNF) (w : Fin (output f).1 → Bool) :
    (output f).2.all (valid (PalomarBridge.extend w))=true ↔
      f.Satisfied (decode f w) ∧
        block (PalomarBridge.extend w) f.n (helpers (PalomarBridge.formula f))=
          prefixes (PalomarBridge.extend (decode f w)) (paddedFormula f) := by
  let boundary := PalomarBridge.extend w
  let source := PalomarBridge.extend (decode f w)
  have zero : boundary (output f).1=false := sentinel_false w
  have sourceZero : source (output f).1=false := by
    have beyond : ¬(output f).1<f.n := by simp [output]
    simp [source,PalomarBridge.extend,beyond]
  have agree : ∀ i,i<f.n → boundary i=source i := by
    intro i hi
    simp [source,decode,boundary,PalomarBridge.extend,PalomarBridge.restrict,hi]
  change (emit f.n (PalomarBridge.formula f)).all (valid boundary)=true ↔ _
  rw [semantics boundary (output f).1 zero,formula_correct,chunks_iff]
  change (block boundary f.n (auxiliaries (paddedFormula f))=prefixes boundary (paddedFormula f) ∧
    evalCNF boundary (paddedFormula f)=true) ↔ _
  rw [budget,prefix_congr f boundary source zero sourceZero agree]
  unfold paddedFormula
  rw [padded_source _ _ boundary zero]
  exact and_comm.trans (and_congr (PalomarBridge.eval_iff f boundary) Iff.rfl)

theorem encoding_copy (f : NPFormal.CNF) (a : Fin f.n → Bool) :
    block (PalomarBridge.extend (encoding f a)) f.n (helpers (PalomarBridge.formula f))=
      prefixes (PalomarBridge.extend a) (paddedFormula f) := by
  let original := PalomarBridge.extend a
  let values := prefixes original (paddedFormula f)
  let extended := extendAt original f.n values
  have len : values.length=helpers (PalomarBridge.formula f) :=
    (prefixes_length original (paddedFormula f)).trans (budget f)
  have support : ∀ i,(output f).1≤i → extended i=false := by
    intro i out
    apply extendAt_support
    simpa only [len,output] using out
  have same : PalomarBridge.extend (encoding f a)=extended := FlatCompiler.extend_restrict _ _ support
  rw [same,← len]
  exact extendAt_block _ _ _

theorem encode_decode (f : NPFormal.CNF) (w : Fin (output f).1 → Bool)
    (accepted : (output f).2.all (valid (PalomarBridge.extend w))=true) :
    encoding f (decode f w)=w := by
  have layout := ((characterization f w).mp accepted).2
  funext i
  have get : PalomarBridge.extend w i.val=w i := by simp [PalomarBridge.extend,i.isLt]
  by_cases original : i.val<f.n
  · simp [encoding,extendAt,original,decode,PalomarBridge.extend,PalomarBridge.restrict,i.isLt]
  · have offset : i.val-f.n<helpers (PalomarBridge.formula f) := by
      have bound : i.val<f.n+helpers (PalomarBridge.formula f) := i.isLt
      omega
    have value := congrArg (fun values : List Bool => values.getD (i.val-f.n) false) layout
    rw [block_getD _ _ _ _ offset,show f.n+(i.val-f.n)=i.val by omega,get] at value
    simpa only [encoding,extendAt,ite_eq_right original] using value.symm

theorem encoding_accepts (f : NPFormal.CNF) (a : Fin f.n → Bool) (good : f.Satisfied a) :
    (output f).2.all (valid (PalomarBridge.extend (encoding f a)))=true := by
  apply (characterization f _).mpr
  rw [decode_encode]
  exact ⟨good,encoding_copy f a⟩

def reduction : ParsimoniousReduction satProblem problem where
  map := output
  witnesses f := {
    encode w := ⟨encoding f w.val,encoding_accepts f w.val w.property⟩
    decode w := ⟨decode f w.val,((characterization f w.val).mp w.property).1⟩
    decode_encode w := Subtype.ext (decode_encode f w.val)
    encode_decode w := Subtype.ext (encode_decode f w.val w.property) }

theorem output_bounds (f : NPFormal.CNF) :
    ∀ entry∈(output f).2,Below (output f).1 entry ∧ (scope entry).length≤3 :=
  bounds f.n _ (input_below f)

end NPFormal.CSPPrefix
