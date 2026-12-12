import NaeTape
import ExactOneTerminals

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactOneTape
open Complexity.SAT TripleBridge
open NaeTape (Raw RTriple gateInputs residual lastHit)
open FlatCompiler (positive negative block)

def row (a : Assignment) (t : RTriple) : Bool :=
  truth true (evalLiteral a t.1) (evalLiteral a t.2.1) (evalLiteral a t.2.2)

def holdsTape (a : Assignment) (ts : List RTriple) : Bool := ts.all (row a)

theorem exact_truth (a b c : Bool) : truth true a b c = true ↔ BooleanGadgets.exactOne a b c := by
  unfold BooleanGadgets.exactOne
  cases a <;> cases b <;> cases c <;> decide

theorem terminal_truth (a b c : Bool) : truth true a b c = ExactOneTerminals.triple a b c := by
  cases a <;> cases b <;> cases c <;> decide

def gate (start : Nat) (a b : Raw) : List RTriple :=
  let z := positive start
  let u := positive (start+1)
  let v := positive (start+2)
  let w := positive (start+3)
  [(a,negative z,u),(b,negative z,v),(u,v,w)]

def binaryTrace (a b : Bool) : List Bool :=
  let z := a || b
  let u := z && !a
  let v := z && !b
  [z,u,v,!(u || v)]

private theorem block_four (a : Assignment) (start : Nat) :
    block a start 4 = [a start,a (start+1),a (start+2),a (start+3)] := by
  simp [FlatCompiler.block_succ, Nat.add_assoc]

theorem gate_iff (a : Assignment) (start : Nat) (x y : Raw) :
    holdsTape a (gate start x y) = true ↔ block a start 4 = binaryTrace (evalLiteral a x) (evalLiteral a y) := by
  simp only [gate,holdsTape,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff,row,
    FlatCompiler.eval_positive,FlatCompiler.eval_negative,exact_truth,block_four,binaryTrace,List.cons.injEq]
  simpa only [BooleanGadgets.exactOneOr,and_true] using
    (BooleanGadgets.exactOneOr_iff (evalLiteral a x) (evalLiteral a y) (a start)
      (a (start+1)) (a (start+2)) (a (start+3)))

def terminalExtra (compact : Bool) (last : Option Raw) : Nat :=
  if compact && last.isSome then 1 else 0

def terminal (compact : Bool) (reference start : Nat) (a : Raw) (last : Option Raw) : RTriple :=
  if compact then
    match last with
    | none => (a,negative a,negative a)
    | some b => (negative a,negative b,positive start)
  else (a,positive reference,positive reference)

def terminalTrace (compact : Bool) (last : Option Bool) (a : Bool) : List Bool :=
  if compact then last.toList.map (fun b => a && b) else []

private theorem terminalTrace_length (compact : Bool) (last : Option Raw) (a : Assignment) (x : Bool) :
    (terminalTrace compact (last.map (evalLiteral a)) x).length = terminalExtra compact last := by
  cases compact <;> cases last <;> rfl

private theorem terminal_iff (a : Assignment) (compact : Bool) (reference start : Nat)
    (x : Raw) (last : Option Raw)
    (anchor : compact = false → a reference = false) (absent : compact = false → last = none) :
    row a (terminal compact reference start x last) = true ↔
      block a start (terminalExtra compact last) = terminalTrace compact (last.map (evalLiteral a)) (evalLiteral a x) ∧
      (evalLiteral a x || lastHit a last) = true := by
  cases compact with
  | false =>
    have eq := absent rfl
    subst last
    have pinned : a reference = false := anchor rfl
    cases h : evalLiteral a x <;>
      simp [terminal,terminalExtra,terminalTrace,row,lastHit,pinned,h,truth,FiniteRegions.indicator]
  | true =>
    cases last with
    | none =>
      simp [terminal,terminalExtra,terminalTrace,row,terminal_truth,lastHit,ExactOneTerminals.unit_terminal]
    | some y =>
      simp [terminal,terminalExtra,terminalTrace,row,terminal_truth,lastHit,FlatCompiler.block_succ,
        ExactOneTerminals.binary_terminal,and_comm]

/-- In both layouts the same four-bit OR block feeds the next gate.
    The compact terminal leaves the last binary OR output implicit. -/
def chain (compact : Bool) (reference start : Nat) (head : Raw) (last : Option Raw) :
    List Raw → List RTriple
  | [] => [terminal compact reference start head last]
  | b::rest => gate start head b ++ chain compact reference (start+4) (positive start) last rest

def trace (compact : Bool) (last : Option Bool) (head : Bool) : List Bool → List Bool
  | [] => terminalTrace compact last head
  | b::rest => binaryTrace head b ++ trace compact last (head || b) rest

theorem chain_iff (a : Assignment) (compact : Bool) (reference start : Nat) (head : Raw)
    (last : Option Raw) (xs : List Raw)
    (anchor : compact = false → a reference = false) (absent : compact = false → last = none) :
    holdsTape a (chain compact reference start head last xs) = true ↔
      block a start (4*xs.length + terminalExtra compact last) =
        trace compact (last.map (evalLiteral a)) (evalLiteral a head) (xs.map (evalLiteral a)) ∧
      (evalLiteral a head || xs.any (evalLiteral a) || lastHit a last) = true := by
  induction xs generalizing start head with
  | nil =>
    simpa [chain,holdsTape,trace] using terminal_iff a compact reference start head last anchor absent
  | cons b xs ih =>
    have step : holdsTape a (chain compact reference start head last (b::xs)) = true ↔
        holdsTape a (gate start head b) = true ∧
          holdsTape a (chain compact reference (start+4) (positive start) last xs) = true := by
      simp [chain,holdsTape,List.all_append,Bool.and_eq_true_iff]
    rw [step,gate_iff,ih (start+4) (positive start)]
    rw [show 4*(b::xs).length + terminalExtra compact last =
        4 + (4*xs.length + terminalExtra compact last) by simp; omega,
        FlatCompiler.block_append a start 4 (4*xs.length + terminalExtra compact last)]
    simp only [List.map_cons,trace,FlatCompiler.eval_positive,List.any_cons]
    have frontValue (eq : block a start 4 = binaryTrace (evalLiteral a head) (evalLiteral a b)) :
        a start = (evalLiteral a head || evalLiteral a b) := by
      simpa [block_four,binaryTrace] using congrArg List.head? eq
    constructor
    · rintro ⟨eq,tail,ok⟩
      have h := frontValue eq
      exact ⟨by rw [eq,tail,h],by simpa [h,Bool.or_assoc] using ok⟩
    · rintro ⟨tape,ok⟩
      obtain ⟨eq,tail⟩ := List.append_inj tape (by simp [binaryTrace])
      have h := frontValue eq
      exact ⟨eq,by simpa [h] using tail,by simpa [h,Bool.or_assoc] using ok⟩

def extra (compact : Bool) (c : List Raw) : Nat :=
  4*(gateInputs compact c.tail).length + terminalExtra compact (residual compact c.tail)

def auxiliaries (compact : Bool) (cs : List (List Raw)) : Nat := (cs.map (extra compact)).sum

def clause (compact : Bool) (reference start : Nat) : List Raw → List RTriple
  | [] => [(positive 0,positive 0,positive 0)]
  | a::xs => chain compact reference start a (residual compact xs) (gateInputs compact xs)

def tape (compact : Bool) (reference start : Nat) : List (List Raw) → List RTriple
  | [] => []
  | c::cs => clause compact reference start c ++ tape compact reference (start+extra compact c) cs

def clauseTrace (compact : Bool) (a : Assignment) : List Raw → List Bool
  | [] => []
  | h::xs => trace compact ((residual compact xs).map (evalLiteral a)) (evalLiteral a h)
      ((gateInputs compact xs).map (evalLiteral a))

def traces (compact : Bool) (a : Assignment) (cs : List (List Raw)) : List Bool := cs.flatMap (clauseTrace compact a)

@[simp] theorem trace_length (compact : Bool) (last : Option Raw) (a : Assignment)
    (head : Bool) (xs : List Bool) :
    (trace compact (last.map (evalLiteral a)) head xs).length = 4*xs.length + terminalExtra compact last := by
  induction xs generalizing head with
  | nil => simp [trace,terminalTrace_length]
  | cons b rest ih => simp [trace,binaryTrace,ih]; omega

@[simp] theorem clauseTrace_length (compact : Bool) (a : Assignment) (c : List Raw) :
    (clauseTrace compact a c).length = extra compact c := by
  cases c with
  | nil => cases compact <;> rfl
  | cons h xs => simp [clauseTrace,extra]

@[simp] theorem traces_length (compact : Bool) (a : Assignment) (cs : List (List Raw)) :
    (traces compact a cs).length = auxiliaries compact cs := by
  simp [traces,auxiliaries,List.length_flatMap,List.map_map,Function.comp_def]

private theorem terminal_split (compact : Bool) (a : Assignment) (xs : List Raw) :
    ((gateInputs compact xs).any (evalLiteral a) || lastHit a (residual compact xs)) =
      xs.any (evalLiteral a) := by
  cases compact
  · simp [gateInputs,residual,lastHit]
  · cases h : xs.getLast? with
    | none =>
      have empty := List.getLast?_eq_none_iff.mp h
      simp [empty,gateInputs,residual,lastHit]
    | some z =>
      have eq : xs.dropLast ++ [z] = xs := by
        simpa [List.dropLast_eq_take,h] using List.take_append_getLast? xs
      calc
        _ = (xs.dropLast ++ [z]).any (evalLiteral a) := by
          simp [gateInputs,residual,lastHit,h,List.any_append]
        _ = _ := by rw [eq]

theorem clause_iff (a : Assignment) (compact : Bool) (reference start : Nat) (c : List Raw)
    (anchor : compact = false → a reference = false) :
    holdsTape a (clause compact reference start c) = true ↔
      block a start (extra compact c) = clauseTrace compact a c ∧ evalClause a c = true := by
  cases c with
  | nil =>
    simp only [clause,row,holdsTape,List.all_cons,List.all_nil,Bool.and_true,FlatCompiler.eval_positive,
      evalClause,List.any_nil,Bool.false_eq_true,and_false]
    cases a 0 <;> decide
  | cons x xs =>
    rw [clause,chain_iff a compact reference start x _ _ anchor (by intro h; simp [residual,h])]
    rw [Bool.or_assoc,terminal_split]
    simp [extra,clauseTrace,evalClause,List.any_map,Function.comp_def]

theorem tape_iff (a : Assignment) (compact : Bool) (reference start : Nat) (cs : List (List Raw))
    (anchor : compact = false → a reference = false) :
    holdsTape a (tape compact reference start cs) = true ↔
      block a start (auxiliaries compact cs) = traces compact a cs ∧ evalCNF a cs = true := by
  induction cs generalizing start with
  | nil => simp [tape,holdsTape,auxiliaries,traces,evalCNF]
  | cons c cs ih =>
    have step : holdsTape a (tape compact reference start (c::cs)) = true ↔
        holdsTape a (clause compact reference start c) = true ∧
          holdsTape a (tape compact reference (start+extra compact c) cs) = true := by
      simp [tape,holdsTape,List.all_append,Bool.and_eq_true_iff]
    rw [step,clause_iff _ _ _ _ _ anchor,ih]
    change _ ↔ block a start (extra compact c + auxiliaries compact cs) =
        clauseTrace compact a c ++ traces compact a cs ∧ evalCNF a (c::cs) = true
    rw [FlatCompiler.block_append,evalCNF_cons,Bool.and_eq_true_iff]
    constructor
    · rintro ⟨⟨u,accept⟩,⟨v,rest⟩⟩
      exact ⟨by rw [u,v],accept,rest⟩
    · rintro ⟨eq,accept,rest⟩
      obtain ⟨u,v⟩ := List.append_inj eq (by simp)
      exact ⟨⟨u,accept⟩,⟨v,rest⟩⟩

end NPFormal.ExactOneTape
