import NPFormal.LoweredBlocks
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CircuitGateBlocks
open GadgetSubstitution FunctionalBlocks

def orRows {n : Nat} (args : List (Signed (Fin n))) : Formula (Fin (n+1)) :=
  let t := helper n 1 0
  (args.map signedInput ++ [t.neg]) :: args.map (fun x => [(signedInput x).neg,t])

theorem or_semantics {n : Nat} (args : List (Signed (Fin n)))
    (x : Fin n → Bool) (y : Fin 1 → Bool) :
    evaluate .cnf (orRows args) ((PrivateLayout.join n 1 Bool).encode (x,y)) = true ↔
      y=BooleanCells.values (args.any (fun l => l.eval x)) := by
  rw [BooleanCells.values_iff]
  cases out : y 0 <;>
    simp [orRows,evaluate,rowTruth,List.any_append,List.any_map,List.all_map,
      Function.comp_def,out,List.all_eq_true,List.any_eq_false]

def rawOr {n : Nat} (args : List (Signed (Fin n))) : Block n 1 where
  rows := orRows args
  values x := BooleanCells.values (args.any (fun l => l.eval x))
  correct := or_semantics args

theorem raw_or_dimensions {n : Nat} (args : List (Signed (Fin n))) :
    (orRows args).length=args.length+1 ∧ ((orRows args).map List.length).sum=3*args.length+1 := by
  have binary : ∀ xs : List (Signed (Fin n)), (xs.map (fun _ => (2 : Nat))).sum=2*xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons l ls ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; omega
  constructor <;> simp only [orRows,List.length_cons,List.length_map,List.map_cons,List.sum_cons,List.length_append,
    List.length_nil,List.map_map,Function.comp_def,binary] <;> omega

structure Fragment (n : Nat) (narrow : Bool) where
  dim : Nat
  program : Program n dim
  output : Signed (Fin dim)
  bounded : narrow=true → Program.Bounded program 3

def alias {n : Nat} {narrow : Bool} (wire : Signed (Fin n)) : Fragment n narrow :=
  ⟨n,.nil n,wire,fun _ => trivial⟩

def xorGate {n : Nat} {narrow : Bool} (a b : Signed (Fin n)) : Fragment n narrow :=
  ⟨n+1,.snoc (.nil n) (BooleanCells.xor a b),helper n 1 0,fun _ => ⟨trivial,(BooleanCells.width a b).2.2⟩⟩

theorem xor_value {n : Nat} {narrow : Bool} (a b : Signed (Fin n)) (x : Fin n → Bool) :
    let f := xorGate (narrow:=narrow) a b
    f.output.eval (f.program.eval x) = (a.eval x != b.eval x) := by
  change (helper n 1 0).eval (extend (BooleanCells.xor a b) x) = _
  simp [BooleanCells.xor,BooleanCells.values]

def orGate {n : Nat} (narrow : Bool) (args : List (Signed (Fin n))) : Fragment n narrow :=
  let raw := rawOr args
  let block := LoweredBlocks.block narrow raw
  let fit : n < n + LoweredBlocks.extras narrow raw := by
    rw [LoweredBlocks.dimension]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (LoweredBlocks.covers narrow raw)
  ⟨_,.snoc (.nil n) block,⟨⟨n,fit⟩,true⟩,fun h => by
    subst narrow
    exact ⟨trivial,LoweredBlocks.bounded raw⟩⟩

theorem or_value {n : Nat} (narrow : Bool) (args : List (Signed (Fin n))) (x : Fin n → Bool) :
    let f := orGate narrow args
    f.output.eval (f.program.eval x) = args.any (fun l => l.eval x) := by
  have h := LoweredBlocks.value_retained narrow (rawOr args) x (Fin.natAdd n (0 : Fin 1))
  rw [← LoweredBlocks.extend_eq narrow (rawOr args) x] at h
  change (extend (LoweredBlocks.block narrow (rawOr args)) x) ⟨n,_⟩ = _
  exact h.trans (helper_extend (rawOr args) 0 x)

def concat {n m : Nat} {narrow : Bool} (p : Program n m)
    (bounded : narrow=true → p.Bounded 3) (f : Fragment m narrow) : Fragment n narrow :=
  ⟨f.dim,p.concat f.program,f.output,fun h => Program.concat_bounded p f.program 3 (bounded h) (f.bounded h)⟩

theorem concat_value {n m : Nat} {narrow : Bool} (p : Program n m)
    (bounded : narrow=true → p.Bounded 3) (f : Fragment m narrow) (x : Fin n → Bool) :
    (concat p bounded f).output.eval ((concat p bounded f).program.eval x) =
      f.output.eval (f.program.eval (p.eval x)) := by simp [concat,Program.concat_eval]

def andChain {dim : Nat} (narrow : Bool)
    (a : Signed (Fin dim)) (rest : List (Signed (Fin dim))) : Fragment dim narrow :=
  match rest with
  | [] => alias a
  | b::bs =>
    let cell := BooleanCells.conj a b
    let first : Program dim (dim+1) := .snoc (.nil dim) cell
    concat first (fun _ => ⟨trivial,(BooleanCells.width a b).1⟩)
      (andChain narrow (helper dim 1 0) (bs.map signedInput))
termination_by rest.length
decreasing_by simp

theorem and_value {n : Nat} (narrow : Bool) (a : Signed (Fin n)) (rest : List (Signed (Fin n)))
    (x : Fin n → Bool) :
    let f := andChain narrow a rest
    f.output.eval (f.program.eval x) = (a.eval x && rest.all (fun l => l.eval x)) := by
  cases rest with
  | nil =>
    change (andChain narrow a []).output.eval ((andChain narrow a []).program.eval x) = _
    rw [andChain]
    simp [alias,Program.eval]
  | cons b bs =>
    change (andChain narrow a (b::bs)).output.eval ((andChain narrow a (b::bs)).program.eval x) = _
    rw [andChain]
    erw [concat_value]
    erw [and_value narrow (helper n 1 0) (bs.map signedInput) _]
    simp only [Program.eval,helper_extend,BooleanCells.conj,BooleanCells.values,List.all_map,
      Function.comp_def,signedInput_extend,List.all_cons,Bool.and_assoc]
termination_by rest.length
decreasing_by simp

end NPFormal.CircuitGateBlocks
