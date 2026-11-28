import NPFormal.MultiInputOr
import NPFormal.LoweredBlocks
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MatchSupportPrograms
open GadgetSubstitution FunctionalBlocks GuardedPrograms

def gate {n : Nat} (widthThree : Bool) (mismatch : List (Signed (Fin n))) :=
  LoweredBlocks.block widthThree (MultiInputOr.raw mismatch)

def flag {n : Nat} (widthThree : Bool) (mismatch : List (Signed (Fin n))) :
    Signed (Fin (n+LoweredBlocks.extras widthThree (MultiInputOr.raw mismatch))) :=
  let i : Fin (n+1) := Fin.last n
  let bound := LoweredBlocks.covers widthThree (MultiInputOr.raw mismatch)
  ⟨⟨i.val,Nat.lt_of_lt_of_le i.isLt (by rw [LoweredBlocks.dimension]; exact bound)⟩,false⟩

theorem flag_value {n : Nat} (widthThree : Bool) (mismatch : List (Signed (Fin n))) (x : Fin n → Bool) :
    (flag widthThree mismatch).eval (extend (gate widthThree mismatch) x)=
      !(mismatch.any (fun l => l.eval x)) := by
  unfold gate
  rw [LoweredBlocks.extend_eq]
  have retain := LoweredBlocks.value_retained widthThree (MultiInputOr.raw mismatch) x (Fin.last n)
  exact (congrArg Bool.not retain).trans (congrArg Bool.not (helper_extend (MultiInputOr.raw mismatch) 0 x))

structure Group (n : Nat) where
  dimension : Nat
  program : Program n dimension
  flags : List (Signed (Fin dimension))

def lift {n N : Nat} (p : Program n N) (rows : Formula (Fin n)) : Formula (Fin N) :=
  rows.map (List.map (Program.liftLiteral p))

def collect (widthThree : Bool) {n : Nat} (mismatches : Formula (Fin n)) : Group n :=
  match mismatches with
  | [] => ⟨n,.nil n,[]⟩
  | row::tail =>
    let first := Program.snoc (.nil n) (gate widthThree row)
    let next := collect widthThree (lift first tail)
    ⟨next.dimension,Program.concat first next.program,
      Program.liftLiteral next.program (flag widthThree row)::next.flags⟩
termination_by mismatches.length
decreasing_by simp [lift]

theorem negated_bits {n : Nat} (widthThree : Bool) (mismatches : Formula (Fin n)) (x : Fin n → Bool) :
    let g := collect widthThree mismatches
    g.flags.map (fun l => l.eval (Program.eval g.program x))=
      mismatches.map (fun row => !(row.any (fun l => l.eval x))) := by
  match mismatches with
  | [] => rw [collect]; rfl
  | row::tail =>
    let first := Program.snoc (.nil n) (gate widthThree row)
    let lifted := lift first tail
    let next := collect widthThree lifted
    have child := negated_bits widthThree lifted (Program.eval first x)
    rw [collect]
    change ((Program.liftLiteral next.program (flag widthThree row)::next.flags).map
      (fun l => l.eval (Program.eval (Program.concat first next.program) x)))=_
    rw [Program.concat_eval,List.map_cons,Program.liftLiteral_eval,child]
    have head := flag_value widthThree row x
    change (flag widthThree row).eval (Program.eval first x)=_ at head
    rw [head]
    simp [lifted,lift,List.map_map,List.any_map,Function.comp_def]
termination_by mismatches.length
decreasing_by simp_all [lifted,lift]

def emit (widthThree : Bool) {n : Nat} (mismatches : Formula (Fin n)) : PrefixClauses.Result n :=
  let m := collect widthThree mismatches
  let assert := PrefixClauses.emit widthThree m.flags
  ⟨assert.dimension,prepend m.program assert.script⟩

theorem valid (widthThree : Bool) {n : Nat} (mismatches : Formula (Fin n)) (w : Fin n → Bool) :
    GuardedPrograms.valid (emit widthThree mismatches).script w =
      mismatches.any (fun row => !(row.any (fun l => l.eval w))) := by
  unfold emit
  rw [prepend_valid,PrefixClauses.emit_valid]
  simpa only [List.any_map,Function.comp_def,id_eq] using
    congrArg (fun bs : List Bool => bs.any id) (negated_bits widthThree mismatches w)

theorem bounded {n : Nat} (mismatches : Formula (Fin n)) : Bounded (emit true mismatches).script 3 := by
  have groups (ls : Formula (Fin n)) : Program.Bounded (collect true ls).program 3 := by
    let _ := ls
    have induction : ∀ size n,∀ ls : Formula (Fin n),ls.length=size →
        Program.Bounded (collect true ls).program 3 := by
      intro size
      induction size using Nat.strongRecOn with
      | ind size ih =>
        intro source rs number
        match rs with
        | [] => rw [collect]; trivial
        | row::tail =>
          let first := Program.snoc (.nil source) (gate true row)
          let next := lift first tail
          have short : next.length<size := by simp [next,lift] at *; omega
          have child := ih next.length short _ next rfl
          rw [collect]
          exact Program.concat_bounded first (collect true next).program 3
            ⟨trivial,LoweredBlocks.bounded (MultiInputOr.raw row)⟩ child
    exact induction ls.length n ls rfl
  exact prepend_bounded _ _ 3 (groups mismatches) (PrefixClauses.bounded _)

end NPFormal.MatchSupportPrograms
