import NPFormal.PalomarBridge
import NPFormal.Emitted
set_option linter.unusedSimpArgs false

/-! Fresh natural-number variable IDs for the full-iff prefix compiler.
Index i here is Python's signed literal magnitude i+1. -/

namespace NPFormal.FlatCompiler
open Complexity.SAT

def positive (v : Nat) : Complexity.SAT.Literal := ⟨v,true⟩
def negative (l : Complexity.SAT.Literal) : Complexity.SAT.Literal := ⟨l.var,!l.positive⟩

@[simp] theorem eval_positive (a : Assignment) (v : Nat) :
    evalLiteral a (positive v) = a v := rfl

@[simp] theorem eval_negative (a : Assignment) (l : Complexity.SAT.Literal) :
    evalLiteral a (negative l) = !(evalLiteral a l) := by
  cases l with
  | mk v sign => cases sign <;> simp [negative,evalLiteral]

def clause (start : Nat) (xs : Complexity.SAT.Clause) : Complexity.SAT.CNF :=
  match xs with
  | a::b::c::d::tail =>
    let z := positive start
    [a,b,negative z] :: [negative a,z] :: [negative b,z] ::
      clause (start+1) (z::c::d::tail)
  | _ => [xs]
termination_by xs.length
decreasing_by simp_all <;> omega

def extra (xs : Complexity.SAT.Clause) : Nat := xs.length-3
def auxiliaries (cs : Complexity.SAT.CNF) : Nat := (cs.map extra).sum

def formula (start : Nat) : Complexity.SAT.CNF → Complexity.SAT.CNF
  | [] => []
  | c::cs => clause start c ++ formula (start+extra c) cs

def block (a : Assignment) (start size : Nat) : List Bool :=
  List.ofFn (fun i : Fin size => a (start+i.val))

@[simp] theorem block_length (a : Assignment) (start size : Nat) :
    (block a start size).length = size := by simp [block]

@[simp] theorem block_zero (a : Assignment) (start : Nat) : block a start 0 = [] := rfl

theorem block_succ (a : Assignment) (start size : Nat) :
    block a start (size+1) = a start :: block a (start+1) size := by
  simp [block,List.ofFn_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem block_append (a : Assignment) (start left right : Nat) :
    block a start (left+right) = block a start left ++ block a (start+left) right := by
  induction left generalizing start with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add,block_succ,block_succ,ih]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Literal evaluation of the concrete fresh-ID clauses is exactly the
previously proved truth-valued prefix emitter, for every target assignment. -/
theorem clause_evaluation (a : Assignment) (start : Nat) (xs : Complexity.SAT.Clause) :
    (clause start xs).map (List.map (evalLiteral a)) =
      emitted (xs.map (evalLiteral a)) (block a start (extra xs)) := by
  have claim : ∀ k, ∀ ys : Complexity.SAT.Clause, ys.length = k → ∀ s,
      (clause s ys).map (List.map (evalLiteral a)) =
        emitted (ys.map (evalLiteral a)) (block a s (extra ys)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro ys hlen s
      match ys with
      | [] => simp [clause,extra,emitted]
      | [p] => simp [clause,extra,emitted]
      | [p,q] => simp [clause,extra,emitted]
      | [p,q,r] => simp [clause,extra,emitted]
      | p::q::r::t::tail =>
        have hi := ih _ (by simp only [List.length_cons] at hlen ⊢; omega)
          (positive s::r::t::tail) rfl (s+1)
        have he : extra (p::q::r::t::tail) = tail.length+1 := by simp [extra] <;> omega
        simp only [clause,List.map_cons,eval_negative,eval_positive,he,block_succ,emitted]
        rw [hi]
        simp only [extra,List.length_cons,eval_positive,List.map_cons]
        congr 2 <;> omega
  exact claim xs.length xs rfl start

theorem clause_correct (a : Assignment) (start : Nat) (xs : Complexity.SAT.Clause) :
    evalCNF a (clause start xs) = true ↔
      splitHolds (xs.map (evalLiteral a)) (block a start (extra xs)) := by
  have h := emitted_correct (xs.map (evalLiteral a)) (block a start (extra xs))
  rw [← clause_evaluation] at h
  simpa [holds,evalCNF,evalClause,List.all_map,List.any_map,Function.comp_def] using h

def chunks (a : Assignment) (start : Nat) : Complexity.SAT.CNF → Prop
  | [] => True
  | c::cs => splitHolds (c.map (evalLiteral a)) (block a start (extra c)) ∧
      chunks a (start+extra c) cs

theorem formula_correct (a : Assignment) (start : Nat) (cs : Complexity.SAT.CNF) :
    evalCNF a (formula start cs) = true ↔ chunks a start cs := by
  induction cs generalizing start with
  | nil => simp [formula,chunks]
  | cons c cs ih =>
    simp only [formula,evalCNF_append,Bool.and_eq_true,clause_correct,chunks,ih]

def prefixes (a : Assignment) (cs : Complexity.SAT.CNF) : List Bool :=
  cs.flatMap (fun c => prefixValues (c.map (evalLiteral a)))

@[simp] theorem prefixes_length (a : Assignment) (cs : Complexity.SAT.CNF) :
    (prefixes a cs).length = auxiliaries cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [prefixes,List.flatMap_cons,prefixValues_length,auxiliaries,extra] at *; omega

/-- Whole-formula semantics: all original clauses hold and the contiguous
fresh-ID interval is exactly the canonical concatenation of prefixes. -/
theorem chunks_iff (a : Assignment) (start : Nat) (cs : Complexity.SAT.CNF) :
    chunks a start cs ↔ block a start (auxiliaries cs) = prefixes a cs ∧ evalCNF a cs = true := by
  induction cs generalizing start with
  | nil => simp [chunks,auxiliaries,prefixes]
  | cons c cs ih =>
    have len : (block a start (extra c)).length = (prefixValues (c.map (evalLiteral a))).length := by
      simp [extra,prefixValues_length]
    have pair :
        block a start (extra c) ++ block a (start+extra c) (auxiliaries cs) =
          prefixValues (c.map (evalLiteral a)) ++ prefixes a cs ↔
        block a start (extra c) = prefixValues (c.map (evalLiteral a)) ∧
          block a (start+extra c) (auxiliaries cs) = prefixes a cs :=
      ⟨fun h => List.append_inj h len,fun ⟨h,g⟩ => by rw [h,g]⟩
    have ha : auxiliaries (c::cs) = extra c + auxiliaries cs := rfl
    have hp : prefixes a (c::cs) = prefixValues (c.map (evalLiteral a)) ++ prefixes a cs := rfl
    rw [chunks,splitHolds_iff,ih,ha,hp,block_append,pair,evalCNF_cons]
    simp [evalClause,List.any_map,Function.comp_def,and_assoc,and_left_comm,and_comm]

theorem block_getD (a : Assignment) (start size i : Nat) (hi : i < size) :
    (block a start size).getD i false = a (start+i) := by
  simp [block,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi]

theorem block_eq_list (a : Assignment) (start : Nat) (values : List Bool)
    (h : ∀ i, i < values.length → a (start+i) = values.getD i false) :
    block a start values.length = values := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have he := (block_getD a start values.length i hj).trans (h i hj)
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,Option.getD_some] using he

def extendAt (a : Assignment) (start : Nat) (values : List Bool) : Assignment :=
  fun i => if i < start then a i else values.getD (i-start) false

theorem extendAt_original (a : Assignment) (start : Nat) (values : List Bool)
    (i : Nat) (hi : i < start) : extendAt a start values i = a i := by simp [extendAt,hi]

theorem extendAt_block (a : Assignment) (start : Nat) (values : List Bool) :
    block (extendAt a start values) start values.length = values := by
  apply block_eq_list
  intro i _
  have hn : ¬ start+i < start := by omega
  have hs : start+i-start = i := by omega
  simp [extendAt,hn,hs]

theorem extendAt_support (a : Assignment) (start : Nat) (values : List Bool)
    (i : Nat) (hi : start+values.length ≤ i) : extendAt a start values i = false := by
  have hn : ¬ i < start := by omega
  have hs : values.length ≤ i-start := by omega
  simp [extendAt,hn,List.getD_eq_getElem?_getD,List.getElem?_eq_none hs]

def Below (n : Nat) (cs : Complexity.SAT.CNF) : Prop :=
  ∀ c ∈ cs, ∀ l ∈ c, l.var < n

theorem input_below (f : NPFormal.CNF) : Below f.n (PalomarBridge.formula f) := by
  intro c hc l hl
  obtain ⟨source,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨lit,_,rfl⟩ := List.mem_map.mp hl
  exact lit.index.isLt

theorem source_congr (n : Nat) (cs : Complexity.SAT.CNF) (a b : Assignment)
    (below : Below n cs) (same : ∀ i, i < n → a i = b i) :
    evalCNF a cs = evalCNF b cs ∧ prefixes a cs = prefixes b cs := by
  induction cs with
  | nil => simp [prefixes]
  | cons c cs ih =>
    have hv : c.map (evalLiteral a) = c.map (evalLiteral b) := by
      apply List.map_congr_left
      intro l hl
      have h := same l.var (below c (by simp) l hl)
      simp [evalLiteral,h]
    have hr : Below n cs := fun d hd l hl => below d (by simp [hd]) l hl
    obtain ⟨he,hp⟩ := ih hr
    have hh : evalClause a c = evalClause b c := by
      simpa [evalClause,List.any_map,Function.comp_def] using congrArg (fun xs => xs.any id) hv
    constructor
    · simp [evalCNF_cons,hh,he]
    · change prefixValues (c.map (evalLiteral a)) ++ prefixes a cs =
        prefixValues (c.map (evalLiteral b)) ++ prefixes b cs
      rw [hv,hp]

theorem extend_restrict (n : Nat) (a : Assignment) (h : ∀ i, n ≤ i → a i = false) :
    PalomarBridge.extend (PalomarBridge.restrict n a) = a := by
  funext i
  by_cases hi : i < n
  · simp [PalomarBridge.extend,PalomarBridge.restrict,hi]
  · simp [PalomarBridge.extend,hi,h i (by omega)]

def output (f : NPFormal.CNF) : Nat × Complexity.SAT.CNF :=
  let source := PalomarBridge.formula f
  (f.n+auxiliaries source,formula f.n source)

def flatProblem : Problem where
  Instance := Nat × Complexity.SAT.CNF
  Witness i := Fin i.1 → Bool
  valid i w := evalCNF (PalomarBridge.extend w) i.2 = true

def encoding (f : NPFormal.CNF) (a : Fin f.n → Bool) : Fin (output f).1 → Bool :=
  let original := PalomarBridge.extend a
  let values := prefixes original (PalomarBridge.formula f)
  fun i => extendAt original f.n values i.val

theorem encoding_valid (f : NPFormal.CNF) (a : Fin f.n → Bool) (ha : f.Satisfied a) :
    evalCNF (PalomarBridge.extend (encoding f a)) (output f).2 = true := by
  let cs := PalomarBridge.formula f
  let original := PalomarBridge.extend a
  let values := prefixes original cs
  let target := extendAt original f.n values
  have hs : evalCNF original cs = true := (PalomarBridge.eval_iff f original).mpr (by
    simpa only [original,PalomarBridge.restrict_extend] using ha)
  have support : ∀ i, f.n+auxiliaries cs ≤ i → target i = false := by
    intro i hi
    apply extendAt_support
    simpa only [values,prefixes_length] using hi
  have extended : PalomarBridge.extend (encoding f a) = target :=
    extend_restrict (f.n+auxiliaries cs) target support
  rw [extended]
  change evalCNF target (formula f.n cs) = true
  rw [formula_correct,chunks_iff]
  have hc := source_congr f.n cs target original (input_below f)
    (fun i hi => extendAt_original original f.n values i hi)
  refine ⟨?_,hc.1.trans hs⟩
  rw [hc.2]
  have hblock := extendAt_block original f.n values
  simpa only [values,prefixes_length] using hblock

theorem decoding_valid (f : NPFormal.CNF) (w : Fin (output f).1 → Bool)
    (hw : evalCNF (PalomarBridge.extend w) (output f).2 = true) :
    f.Satisfied (PalomarBridge.restrict f.n (PalomarBridge.extend w)) := by
  change evalCNF (PalomarBridge.extend w) (formula f.n (PalomarBridge.formula f)) = true at hw
  have hs := ((chunks_iff _ _ _).mp ((formula_correct _ _ _).mp hw)).2
  exact (PalomarBridge.eval_iff f _).mp hs

theorem decode_encode (f : NPFormal.CNF) (a : Fin f.n → Bool) :
    PalomarBridge.restrict f.n (PalomarBridge.extend (encoding f a)) = a := by
  funext i
  have hi : i.val < (output f).1 := by simp only [output]; omega
  simp [PalomarBridge.restrict,PalomarBridge.extend,encoding,extendAt,hi,i.isLt]

theorem encode_decode (f : NPFormal.CNF) (w : Fin (output f).1 → Bool)
    (hw : evalCNF (PalomarBridge.extend w) (output f).2 = true) :
    encoding f (PalomarBridge.restrict f.n (PalomarBridge.extend w)) = w := by
  let cs := PalomarBridge.formula f
  let target := PalomarBridge.extend w
  let original := PalomarBridge.extend (PalomarBridge.restrict f.n target)
  have hm : ∀ i, i < f.n → original i = target i := by
    intro i hi
    simp [original,PalomarBridge.extend,PalomarBridge.restrict,hi]
  have hc := source_congr f.n cs original target (input_below f) hm
  have hp : block target f.n (auxiliaries cs) = prefixes target cs :=
    ((chunks_iff _ _ _).mp ((formula_correct _ _ _).mp hw)).1
  funext i
  have hit : target i.val = w i := by simp [target,PalomarBridge.extend,i.isLt]
  change extendAt original f.n (prefixes original cs) i.val = w i
  by_cases hi : i.val < f.n
  · rw [extendAt_original _ _ _ _ hi,hm _ hi,hit]
  · have hj : i.val-f.n < auxiliaries cs := by have h := i.isLt; change i.val < f.n+auxiliaries cs at h; omega
    have he := congrArg (fun xs => xs.getD (i.val-f.n) false) hp
    rw [block_getD _ _ _ _ hj] at he
    have hx : f.n+(i.val-f.n) = i.val := by omega
    rw [hx,hit] at he
    simp only [extendAt,hi,↓reduceIte,hc.2]
    exact he.symm

/-- A genuine flattened output instance and a witness bijection, with no
source-layout object retained in the destination instance. -/
def reduction : ParsimoniousReduction satProblem flatProblem where
  map := output
  witnesses f := {
    encode := fun a => ⟨encoding f a.val,encoding_valid f a.val a.property⟩
    decode := fun w => ⟨PalomarBridge.restrict f.n (PalomarBridge.extend w.val),decoding_valid f w.val w.property⟩
    decode_encode := fun a => Subtype.ext (decode_encode f a.val)
    encode_decode := fun w => Subtype.ext (encode_decode f w.val w.property)
  }

end NPFormal.FlatCompiler
