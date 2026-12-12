import ExactOneTape
import NaeEmission

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactOneEmission
open Complexity.SAT TripleBridge ExactOneTape
open NaeTape (Raw RTriple gateInputs residual)
open NaeEmission (bounded bounded_mono pack typedTriple literal_values)
open FlatCompiler (positive negative)

private theorem chain_below (compact : Bool) (ref start : Nat) (head : Raw) (last : Option Raw)
    (xs : List Raw) (refBelow : compact = false → ref < start) (headBelow : head.var < start)
    (lastBelow : ∀ l, last = some l → l.var < start) (legal : ∀ l ∈ xs, l.var < start) :
    ∀ t ∈ chain compact ref start head last xs,
      bounded (start + (4*xs.length + terminalExtra compact last)) t := by
  induction xs generalizing start head with
  | nil =>
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    cases compact with
    | false =>
      simp [terminal,terminalExtra,bounded,positive,headBelow,refBelow rfl]
    | true =>
      cases last with
      | none => simp [terminal,terminalExtra,bounded,negative,headBelow]
      | some b =>
        have h := lastBelow b rfl
        simp only [terminal,terminalExtra,bounded,List.length_nil,Bool.true_and,Option.isSome,
          ite_true,Nat.mul_zero,Nat.zero_add,negative,positive]
        omega
  | cons b rest ih =>
    intro t ht
    have bBelow := legal b (by simp)
    rcases List.mem_append.mp ht with here | later
    · simp only [gate,List.mem_cons,List.mem_nil_iff,or_false] at here
      rcases here with rfl | rfl | rfl <;>
        simp only [bounded,positive,negative,List.length_cons] <;> omega
    · have h := ih (start+4) (positive start) (fun ended => by have ht' := refBelow ended; omega)
        (by change start < start+4; omega) (fun l eq => by have h' := lastBelow l eq; omega)
        (fun l hit => by have h' := legal l (by simp [hit]); omega) t later
      exact bounded_mono h (by simp only [List.length_cons]; omega)

private theorem clause_below (compact : Bool) (ref start : Nat) (c : List Raw)
    (refBelow : compact = false → ref < start) (nonempty : c ≠ []) (legal : ∀ l ∈ c, l.var < start) :
    ∀ t ∈ clause compact ref start c, bounded (start+extra compact c) t := by
  cases c with
  | nil => contradiction
  | cons x xs =>
    apply chain_below _ _ _ _ _ _ refBelow (legal x (by simp))
    · intro l hl
      apply legal l (List.mem_cons_of_mem _ ?_)
      cases compact
      · simp [residual] at hl
      · obtain ⟨anchorBits,eq⟩ := List.getLast?_eq_some_iff.mp hl
        simp [eq]
    · intro l hl
      apply legal l (List.mem_cons_of_mem _ ?_)
      cases compact
      · exact hl
      · exact List.dropLast_subset xs hl

theorem tape_below (compact : Bool) (ref start : Nat) (cs : List (List Raw))
    (refBelow : compact = false → ref < start) (nonempty : ∀ c ∈ cs, c ≠ [])
    (legal : FlatCompiler.Below start cs) :
    ∀ t ∈ tape compact ref start cs, bounded (start+auxiliaries compact cs) t := by
  induction cs generalizing start with
  | nil => simp [tape]
  | cons c cs ih =>
    intro t ht
    rcases List.mem_append.mp ht with current | later
    · apply bounded_mono
      · exact clause_below compact ref start c refBelow (nonempty c (by simp)) (legal c (by simp)) t current
      · simp [auxiliaries]
    · have h := ih (start+extra compact c)
        (fun ended => Nat.lt_of_lt_of_le (refBelow ended) (Nat.le_add_right ..))
        (fun row mem => nonempty row (by simp [mem]))
        (fun row hr l hl => Nat.lt_of_lt_of_le (legal row (by simp [hr]) l hl) (Nat.le_add_right ..)) t later
      simpa only [auxiliaries,List.map_cons,List.sum_cons,Nat.add_assoc] using h

theorem pack_semantics (n : Nat) (ts : List RTriple) (safe : ∀ t ∈ ts, bounded n t) (w : Fin n → Bool) :
    TripleBridge.accepts .exactOne (pack n ts safe) w = holdsTape (PalomarBridge.extend w) ts := by
  have localEq : (pack n ts safe).tape.all (TripleBridge.holds true w) =
      holdsTape (PalomarBridge.extend w) ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have tail := ih (fun v mem => safe v (List.mem_cons_of_mem t mem))
      have head : TripleBridge.holds true w (typedTriple n t (safe t (by simp))) =
          row (PalomarBridge.extend w) t := by
        simp [TripleBridge.holds,typedTriple,row,literal_values]
      change (TripleBridge.holds true w (typedTriple n t (safe t (by simp))) &&
        (pack n ts (fun v mem => safe v (List.mem_cons_of_mem t mem))).tape.all
          (TripleBridge.holds true w)) = _
      rw [head,tail]
      rfl
  simp [TripleBridge.accepts,Kind.exact,Kind.normalized,pin,satisfied,localEq]

def bad := NaeEmission.bad
def failed := NaeEmission.failed

def anchored (compact : Bool) (f : NPFormal.CNF) : Bool := !compact && !f.clauses.isEmpty

def anchorBits (compact : Bool) (f : NPFormal.CNF) : List Bool :=
  if anchored compact f then [false,true] else []

def header (compact : Bool) (f : NPFormal.CNF) : List RTriple :=
  if anchored compact f then [(positive f.n,positive f.n,positive (f.n+1))] else []

def start (compact : Bool) (f : NPFormal.CNF) : Nat := f.n + (anchorBits compact f).length
def dimension (compact : Bool) (f : NPFormal.CNF) : Nat :=
  start compact f + auxiliaries compact (PalomarBridge.formula f)

theorem clausesBelow (compact : Bool) (f : NPFormal.CNF) : FlatCompiler.Below (start compact f) (PalomarBridge.formula f) :=
  fun c hc l hl => Nat.lt_of_lt_of_le (FlatCompiler.input_below f c hc l hl) (Nat.le_add_right ..)

theorem live_safe (compact : Bool) (f : NPFormal.CNF) (live : bad f = false) :
    ∀ t ∈ header compact f ++ tape compact f.n (start compact f) (PalomarBridge.formula f),
      bounded (dimension compact f) t := by
  cases f with
  | mk n cs =>
    cases cs with
    | nil => simp [header,anchored,PalomarBridge.formula,tape]
    | cons c cs =>
      let f : NPFormal.CNF := ⟨n,c::cs⟩
      have pinBelow (h : compact = false) : f.n < start compact f := by
        simp [start,anchorBits,anchored,f,h]
      have noEmpty : ∀ row ∈ PalomarBridge.formula f, row ≠ [] := by
        intro row seen eq
        obtain ⟨src,mem,layout⟩ := List.mem_map.mp seen
        have rejects := List.any_eq_false.mp live src mem
        have vacant := congrArg List.length (layout.trans eq)
        simp only [List.length_map,List.length_nil] at vacant
        simp [List.length_eq_zero_iff.mp vacant] at rejects
      intro t ht
      rcases List.mem_append.mp ht with earlier | later
      · change t ∈ header compact f at earlier
        change bounded (dimension compact f) t
        by_cases mode : anchored compact f = true
        · have singleton : t ∈ [(positive f.n,positive f.n,positive (f.n+1))] := by
            simpa [header,mode] using earlier
          obtain rfl := List.mem_singleton.mp singleton
          simp [bounded,dimension,start,anchorBits,mode,positive] <;> omega
        · simp [header,mode] at earlier
      · exact tape_below compact _ _ _ pinBelow noEmpty (clausesBelow compact f) t later

def live (compact : Bool) (f : NPFormal.CNF) (ok : bad f = false) : Input :=
  pack (dimension compact f) (header compact f ++ tape compact f.n (start compact f) (PalomarBridge.formula f))
    (live_safe compact f ok)

def output (compact : Bool) (f : NPFormal.CNF) : Input := if h : bad f = false then live compact f h else failed

theorem header_iff (compact : Bool) (f : NPFormal.CNF) (a : Assignment) :
    holdsTape a (header compact f) = true ↔
      FlatCompiler.block a f.n (anchorBits compact f).length = anchorBits compact f := by
  cases h : anchored compact f with
  | false => simp [header,anchorBits,h,holdsTape]
  | true =>
    simp only [header,anchorBits,h,ite_true,holdsTape,List.all_cons,List.all_nil,Bool.and_true,row,
      FlatCompiler.eval_positive,List.length_cons,List.length_nil,FlatCompiler.block_succ,
      FlatCompiler.block_zero,List.cons.injEq]
    cases a f.n <;> cases a (f.n+1) <;> decide

theorem live_iff (compact : Bool) (f : NPFormal.CNF) (ok : bad f = false) (w : Fin (dimension compact f) → Bool) :
    TripleBridge.accepts .exactOne (live compact f ok) w = true ↔
    let a := PalomarBridge.extend w
    FlatCompiler.block a f.n ((anchorBits compact f).length + auxiliaries compact (PalomarBridge.formula f)) =
      anchorBits compact f ++ traces compact a (PalomarBridge.formula f) ∧ evalCNF a (PalomarBridge.formula f) = true := by
  let a := PalomarBridge.extend w
  have sem := pack_semantics (dimension compact f)
    (header compact f ++ tape compact f.n (start compact f) (PalomarBridge.formula f))
    (live_safe compact f ok) w
  change TripleBridge.accepts .exactOne (live compact f ok) w = _ at sem
  rw [sem]
  simp only [holdsTape,List.all_append,Bool.and_eq_true_iff]
  change (holdsTape a (header compact f) = true ∧
      holdsTape a (tape compact f.n (start compact f) (PalomarBridge.formula f)) = true) ↔ _
  rw [header_iff,FlatCompiler.block_append]
  have step (h : FlatCompiler.block a f.n (anchorBits compact f).length = anchorBits compact f) :
      holdsTape a (tape compact f.n (start compact f) (PalomarBridge.formula f)) = true ↔
      FlatCompiler.block a (start compact f) (auxiliaries compact (PalomarBridge.formula f)) =
        traces compact a (PalomarBridge.formula f) ∧ evalCNF a (PalomarBridge.formula f) = true := by
    by_cases empty : f.clauses = []
    · simp [PalomarBridge.formula,empty,tape,holdsTape,auxiliaries,traces,evalCNF]
    · apply tape_iff
      intro anchoredMode
      have source : f.clauses.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
      have firstFalse := congrArg List.head? h
      simpa [anchorBits,anchored,anchoredMode,source,FlatCompiler.block_succ] using firstFalse
  constructor
  · rintro ⟨h,rest⟩
    obtain ⟨eq,sat⟩ := (step h).mp rest
    change (FlatCompiler.block a f.n (anchorBits compact f).length ++
      FlatCompiler.block a (start compact f) (auxiliaries compact (PalomarBridge.formula f))) =
        anchorBits compact f ++ traces compact a (PalomarBridge.formula f) ∧ _
    exact ⟨by rw [h,eq],sat⟩
  · rintro ⟨eq,sat⟩
    obtain ⟨front,back⟩ := List.append_inj eq (by simp)
    exact ⟨front,(step front).mpr ⟨back,sat⟩⟩

end NPFormal.ExactOneEmission
