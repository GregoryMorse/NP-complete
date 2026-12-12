import TripleBridge
import NPFormal.BooleanGadgets

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeTape
open Complexity.SAT TripleBridge

abbrev Raw := Complexity.SAT.Literal
abbrev Word := Complexity.SAT.Assignment
abbrev RTriple := Raw × Raw × Raw

def reference : Raw := FlatCompiler.positive 0
def shift (l : Raw) : Raw := ⟨l.var + 1,l.positive⟩

def shifted (f : NPFormal.CNF) : Complexity.SAT.CNF :=
  (PalomarBridge.formula f).map (List.map shift)

def tripleTape (t : RTriple) : List Raw := [t.1,t.2.1,t.2.2]

def row (a : Word) (t : RTriple) : Bool :=
  truth false (evalLiteral a t.1) (evalLiteral a t.2.1) (evalLiteral a t.2.2)

def holdsTape (a : Word) (ts : List RTriple) : Bool := ts.all (row a)

def relative (a : Word) : Word := fun i => Bool.xor (a i) (a 0)

@[simp] theorem relative_reference (a : Word) : relative a 0 = false := by
  cases h' : a 0 <;> simp [relative, h']

private theorem literal_relative (a : Word) (l : Raw) :
    evalLiteral (relative a) l = Bool.xor (evalLiteral a l) (a 0) := by
  obtain ⟨i,s⟩ := l
  cases s <;> cases h : a 0 <;> cases g : a i <;> simp [evalLiteral,relative,h,g]

theorem relative_preserves (a : Word) (ts : List RTriple) :
    holdsTape (relative a) ts = holdsTape a ts := by
  unfold holdsTape
  apply congrArg (fun p => ts.all p)
  funext t
  simp only [row, literal_relative]
  cases a 0 <;> cases evalLiteral a t.1 <;> cases evalLiteral a t.2.1 <;>
    cases evalLiteral a t.2.2 <;> rfl

def gate (a b z : Raw) : List RTriple :=
  [(a,b,FlatCompiler.negative z),(FlatCompiler.negative a,z,reference),
    (FlatCompiler.negative b,z,reference)]

def terminal (a : Raw) (last : Option Raw) : RTriple :=
  match last with
  | none => (a,reference,reference)
  | some b => (a,b,reference)

private theorem row_iff (a : Word) (t : RTriple) :
    row a t = true ↔ BooleanGadgets.nae (evalLiteral a t.1)
      (evalLiteral a t.2.1) (evalLiteral a t.2.2) := by
  unfold row BooleanGadgets.nae
  cases evalLiteral a t.1 <;> cases evalLiteral a t.2.1 <;> cases evalLiteral a t.2.2 <;> decide

private theorem gate_iff (a : Word) (x y z : Raw) (anchor : a 0 = false) :
    holdsTape a (gate x y z) = true ↔ evalLiteral a z = (evalLiteral a x || evalLiteral a y) := by
  rw [← BooleanGadgets.naeOr_anchored_iff]
  simp only [holdsTape,gate,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,row_iff,
    reference, FlatCompiler.eval_positive, FlatCompiler.eval_negative, anchor, BooleanGadgets.naeOr]

def lastHit (a : Word) (last : Option Raw) : Bool :=
  (last.map (evalLiteral a)).getD false

private theorem terminal_iff (a : Word) (x : Raw) (last : Option Raw) (anchor : a 0 = false) :
    row a (terminal x last) = true ↔ (evalLiteral a x || lastHit a last) = true := by
  cases last with
  | none =>
      rw [row_iff]
      simp only [terminal, reference, FlatCompiler.eval_positive, anchor, lastHit,
        Option.map_none, Option.getD_none, Bool.or_false, BooleanGadgets.nae]
      cases evalLiteral a x <;> decide
  | some y =>
      rw [row_iff]
      simp only [terminal, reference, FlatCompiler.eval_positive, anchor, lastHit,
        Option.map_some, Option.getD_some, BooleanGadgets.nae]
      cases evalLiteral a x <;> cases evalLiteral a y <;> decide

/-- Every gate uses a fresh ID. The residual unit or binary disjunction
    consumes one terminal triple and allocates no output coordinate. -/
def chain (start : Nat) (head : Raw) (last : Option Raw) : List Raw → List RTriple
  | [] => [terminal head last]
  | b::rest =>
      let z := FlatCompiler.positive start
      gate head b z ++ chain (start+1) z last rest

def trace (head : Bool) : List Bool → List Bool
  | [] => []
  | b::rest => let z := head || b; z :: trace z rest

@[simp] theorem trace_length (head : Bool) (xs : List Bool) :
    (trace head xs).length = xs.length := by
  induction xs generalizing head with
  | nil => rfl
  | cons b rest ih => simp [trace,ih]

theorem chain_iff (a : Word) (anchor : a 0 = false) (start : Nat) (head : Raw)
    (last : Option Raw) (xs : List Raw) :
    holdsTape a (chain start head last xs) = true ↔
      FlatCompiler.block a start xs.length = trace (evalLiteral a head) (xs.map (evalLiteral a)) ∧
      (evalLiteral a head || xs.any (evalLiteral a) || lastHit a last) = true := by
  induction xs generalizing start head with
  | nil =>
      simp only [chain,holdsTape,List.all_cons,List.all_nil,Bool.and_true,List.length_nil,
        FlatCompiler.block_zero,List.map_nil,trace,true_and,List.any_nil,Bool.or_false]
      exact terminal_iff a head last anchor
  | cons b xs ih =>
      have decomp : holdsTape a (chain start head last (b::xs)) = true ↔
          evalLiteral a (FlatCompiler.positive start) = (evalLiteral a head || evalLiteral a b) ∧
          holdsTape a (chain (start+1) (FlatCompiler.positive start) last xs) = true := by
        simp only [chain,holdsTape,List.all_append,Bool.and_eq_true_iff]
        exact and_congr (gate_iff a head b _ anchor) Iff.rfl
      rw [decomp,ih]
      simp only [FlatCompiler.eval_positive,List.length_cons,FlatCompiler.block_succ,List.map_cons,
        trace,List.any_cons,List.cons.injEq]
      constructor
      · rintro ⟨h,block,accepted⟩
        exact ⟨⟨h, h ▸ block⟩, by simpa [h,Bool.or_assoc] using accepted⟩
      · rintro ⟨⟨h,block⟩,accepted⟩
        exact ⟨h, h.symm ▸ block, by simpa [h,Bool.or_assoc] using accepted⟩

def gateInputs (compact : Bool) (xs : List Raw) : List Raw := if compact then xs.dropLast else xs
def residual (compact : Bool) (xs : List Raw) : Option Raw := if compact then xs.getLast? else none

private theorem terminal_split (compact : Bool) (a : Word) (xs : List Raw) :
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

def extra (compact : Bool) (xs : List Raw) : Nat := (gateInputs compact xs.tail).length
def auxiliaries (compact : Bool) (cs : List (List Raw)) : Nat := (cs.map (extra compact)).sum

def clause (compact : Bool) (start : Nat) : List Raw → List RTriple
  | [] => [(reference,reference,reference)]
  | a::xs => chain start a (residual compact xs) (gateInputs compact xs)

def tape (compact : Bool) (start : Nat) : List (List Raw) → List RTriple
  | [] => []
  | c::cs => clause compact start c ++ tape compact (start+extra compact c) cs

def clauseTrace (compact : Bool) (a : Word) : List Raw → List Bool
  | [] => []
  | head::xs => trace (evalLiteral a head) ((gateInputs compact xs).map (evalLiteral a))

def traces (compact : Bool) (a : Word) (cs : List (List Raw)) : List Bool :=
  cs.flatMap (clauseTrace compact a)

@[simp] theorem clauseTrace_length (compact : Bool) (a : Word) (c : List Raw) :
    (clauseTrace compact a c).length = extra compact c := by
  cases c <;> simp [clauseTrace,extra,gateInputs]

@[simp] theorem traces_length (compact : Bool) (a : Word) (cs : List (List Raw)) :
    (traces compact a cs).length = auxiliaries compact cs := by
  simp [traces,auxiliaries,List.length_flatMap,List.map_map,Function.comp_def]

theorem clause_iff (compact : Bool) (a : Word) (anchor : a 0 = false) (start : Nat)
    (c : List Raw) :
    holdsTape a (clause compact start c) = true ↔
      FlatCompiler.block a start (extra compact c) = clauseTrace compact a c ∧
      evalClause a c = true := by
  cases c with
  | nil => simp [clause,row,holdsTape,reference,FlatCompiler.eval_positive,anchor,truth,evalClause,
      FiniteRegions.indicator]
  | cons x xs =>
      rw [clause,chain_iff a anchor]
      rw [Bool.or_assoc,terminal_split]
      simp [extra,clauseTrace,evalClause,List.any_map,Function.comp_def]

theorem tape_iff (compact : Bool) (a : Word) (anchor : a 0 = false) (start : Nat)
    (cs : List (List Raw)) :
    holdsTape a (tape compact start cs) = true ↔
      FlatCompiler.block a start (auxiliaries compact cs) = traces compact a cs ∧
      evalCNF a cs = true := by
  induction cs generalizing start with
  | nil => simp [tape,holdsTape,auxiliaries,traces,evalCNF]
  | cons c cs ih =>
      have h : holdsTape a (tape compact start (c::cs)) = true ↔
          holdsTape a (clause compact start c) = true ∧
            holdsTape a (tape compact (start+extra compact c) cs) = true := by
        simp [tape,holdsTape,List.all_append,Bool.and_eq_true_iff]
      rw [h, clause_iff compact a anchor, ih]
      change _ ↔ FlatCompiler.block a start (extra compact c + auxiliaries compact cs) =
        clauseTrace compact a c ++ traces compact a cs ∧ evalCNF a (c::cs) = true
      rw [FlatCompiler.block_append,evalCNF_cons,Bool.and_eq_true_iff]
      constructor
      · rintro ⟨⟨u,accept⟩,⟨v,rest⟩⟩
        exact ⟨by rw [u,v],accept,rest⟩
      · rintro ⟨eq,accept,rest⟩
        obtain ⟨u,v⟩ := List.append_inj eq (by simp)
        exact ⟨⟨u,accept⟩,⟨v,rest⟩⟩

theorem extra_formula (compact : Bool) (c : List Raw) :
    extra compact c = c.length - (if compact then 2 else 1) := by
  cases compact <;> simp [extra,gateInputs,List.length_tail,List.length_dropLast,Nat.sub_sub]

theorem chain_size (start : Nat) (head : Raw) (last : Option Raw) (xs : List Raw) :
    (chain start head last xs).length = 1 + 3*xs.length := by
  induction xs generalizing start head with
  | nil => rfl
  | cons b xs ih => simp [chain,gate,ih,Nat.mul_add] <;> omega

theorem tape_size (compact : Bool) (start : Nat) (cs : List (List Raw)) :
    (tape compact start cs).length = cs.length + 3 * auxiliaries compact cs := by
  have size (a : Nat) (c : List Raw) : (clause compact a c).length = 1 + 3*extra compact c := by
    cases c with
    | nil => simp [clause,extra,gateInputs]
    | cons h t => exact chain_size _ _ _ _
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih =>
      simp only [tape,List.length_append,size,ih,auxiliaries,List.map_cons,List.sum_cons,
        List.length_cons,Nat.mul_add]
      omega

end NPFormal.NaeTape
