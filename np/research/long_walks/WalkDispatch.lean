import WalkForestCount
import WalkWidth
import WalkSingletonCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkDispatch
open WalkWords WalkPadding

inductive Branch where
  | order | singleton | component | forest | rank | live
  deriving Repr, DecidableEq

structure Result (g : WalkWords.Instance) (cyclic narrow : Bool) where
  branch : Branch
  formula : CNF
  codec : WitnessEquiv (Solutions (boundedProblem cyclic) g) (Solutions satProblem formula)
  width : narrow=true → ∀ row∈formula.clauses,row.length≤3

def reject (g : WalkWords.Instance) (cyclic narrow : Bool) (branch : Branch)
    (no : Solutions (boundedProblem cyclic) g → False) : Result g cyclic narrow :=
  ⟨branch,WalkRejection.impossible,WalkRejection.reject g cyclic no,by
    intro _ row member
    change row∈[[]] at member
    obtain rfl := List.mem_singleton.mp member
    decide⟩

def truth : CNF := ⟨0,[]⟩

def tiny (g : WalkWords.Instance) (narrow : Bool) (one : g.n=1) (k : g.minimum≤1) :
    Result g false narrow := by
  let w := WalkSingletonCNF.singleton g k ⟨0,by omega⟩
  let model : Solutions satProblem truth :=
    ⟨fun _ => false,(PalomarBridge.satisfied_iff_all truth _).mpr (by simp [truth])⟩
  have unique (x : Solutions (boundedProblem false) g) : x=w := by
    have lower := Nat.le_trans (Nat.le_max_left 1 g.minimum) x.property.1.1
    have upper := x.property.1.2
    have len : x.val.1=w.val.1 := by change x.val.1=1; omega
    apply Subtype.ext
    apply Sigma.ext len
    apply word_heq len
    intro i j _
    apply Fin.ext
    have hi := (x.val.2 i).isLt
    have hj := (w.val.2 j).isLt
    omega
  exact ⟨.singleton,truth,FiniteResolution.singleton w unique model (fun y => by
    apply Subtype.ext
    funext j
    exact Fin.elim0 j),by
      intro _ row member
      exact False.elim (List.not_mem_nil member)⟩

def symmetric (g : WalkWords.Instance) : Bool :=
  (List.finRange g.n).all fun a => (List.finRange g.n).all fun b => g.adjacent a b==g.adjacent b a

theorem symmetry (g : WalkWords.Instance) (ok : symmetric g=true) (a b : Fin g.n) :
    g.adjacent a b=g.adjacent b a :=
  eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp ok a (List.mem_finRange a)) b (List.mem_finRange b))

def loopless (g : WalkWords.Instance) : Bool :=
  (List.finRange g.n).all fun a => !g.adjacent a a

theorem no_loops (g : WalkWords.Instance) (ok : loopless g=true) (a : Fin g.n) : g.adjacent a a=false := by
  have h := List.all_eq_true.mp ok a (List.mem_finRange a)
  change (!g.adjacent a a)=true at h
  cases edge : g.adjacent a a <;> simp [edge] at h ⊢

def edgeless (g : WalkWords.Instance) : Bool :=
  (List.finRange g.n).all fun a => (List.finRange g.n).all fun b => !g.adjacent a b

theorem no_edges (g : WalkWords.Instance) (ok : edgeless g=true) (a b : Fin g.n) : g.adjacent a b=false := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok a (List.mem_finRange a)) b (List.mem_finRange b)
  change (!g.adjacent a b)=true at h
  cases edge : g.adjacent a b <;> simp [edge] at h ⊢

theorem no_long_empty (g : WalkWords.Instance) (cyclic : Bool) (ok : edgeless g=true)
    (low : 2≤minimum g cyclic) (w : Solutions (boundedProblem cyclic) g) : False := by
  have size := Nat.le_trans low w.property.1.1
  have edge := w.property.2.steps ⟨0,by omega⟩ ⟨1,by omega⟩ rfl
  rw [no_edges g ok] at edge
  contradiction

theorem path_only (g : WalkWords.Instance) (cyclic : Bool) (low : minimum g cyclic≤1) :
    cyclic=false ∧ g.minimum≤1 := by
  cases cyclic <;> simp [minimum] at low ⊢ <;> omega

def rank (g : WalkWords.Instance) (narrow : Bool) (k : g.minimum≤1) (empty : edgeless g=true)
    (positive : 0<g.n) : Result g false narrow :=
  if h : narrow=true then
    let f := WalkSingletonCNF.narrow g.n
    ⟨.rank,f.val,WalkSingletonCNF.exactThree g k (no_edges g empty) positive,fun _ => f.property⟩
  else
    ⟨.rank,WalkSingletonCNF.rankCNF g.n,WalkSingletonCNF.exact g k (no_edges g empty) positive,
      fun yes => False.elim (h yes)⟩

def live (g : WalkWords.Instance) (cyclic narrow compact : Bool) (large : 2≤g.n)
    (fits : minimum g cyclic≤g.n) : Result g cyclic narrow :=
  ⟨.live,WalkLiveCNF.output g cyclic narrow compact large,WalkLiveCNF.codec g cyclic narrow compact large fits,
    fun h => h ▸ WalkWidth.narrow g cyclic compact large⟩

def build (g : WalkWords.Instance) (cyclic narrow compact : Bool) : Result g cyclic narrow :=
  if tooLarge : g.n<minimum g cyclic then
    reject g cyclic narrow .order (WalkRejection.over_order g cyclic tooLarge)
  else
    have fits : minimum g cyclic≤g.n := Nat.le_of_not_gt tooLarge
    have positive : 0<g.n := by
      have lower : 0<minimum g cyclic := by cases cyclic <;> simp [minimum] <;> omega
      exact Nat.lt_of_lt_of_le lower fits
    if one : g.n=1 then
      have only := path_only g cyclic (by omega)
      only.1.symm ▸ tiny g narrow one only.2
    else
      have large : 2≤g.n := by omega
      if empty : edgeless g=true then
        if low : 2≤minimum g cyclic then
          reject g cyclic narrow .component (no_long_empty g cyclic empty low)
        else
          have only := path_only g cyclic (by omega)
          only.1.symm ▸ rank g narrow only.2 empty positive
      else if symm : symmetric g=true then
        let labels := WalkComponents.labels g.adjacent
        if small : WalkForestCount.tooShort labels (minimum g cyclic)=true then
          reject g cyclic narrow .component
            (WalkRejection.too_small g cyclic (WalkForestCount.small_components g cyclic (symmetry g symm) small))
        else if h : cyclic=true ∧ loopless g=true then
          if count : WalkForestCount.forest g.adjacent labels=true then
            h.1.symm ▸ reject g true narrow .forest
              (WalkRejection.forest_reject g (WalkForestCount.forestCertificate g (symmetry g symm) (no_loops g h.2) count))
          else live g cyclic narrow compact large fits
        else live g cyclic narrow compact large fits
      else live g cyclic narrow compact large fits

def sat (cyclic compact : Bool) : ParsimoniousReduction (boundedProblem cyclic) satProblem where
  map g := (build g cyclic false compact).formula
  witnesses g := (build g cyclic false compact).codec

def three (cyclic compact : Bool) : ParsimoniousReduction (boundedProblem cyclic) NumericRoutes.threeSatProblem where
  map g := ⟨(build g cyclic true compact).formula,(build g cyclic true compact).width rfl⟩
  witnesses g := (build g cyclic true compact).codec

def pathSat (compact : Bool) : ParsimoniousReduction RegisteredLongestPath.problem satProblem :=
  sourcePath.trans (sat false compact)

def pathThree : ParsimoniousReduction RegisteredLongestPath.problem NumericRoutes.threeSatProblem :=
  sourcePath.trans (three false true)

def cycleSat (compact : Bool) : ParsimoniousReduction SpanningLongestCycle.problem satProblem :=
  sourceCycle.trans (sat true compact)

def cycleThree : ParsimoniousReduction SpanningLongestCycle.problem NumericRoutes.threeSatProblem :=
  sourceCycle.trans (three true true)

end NPFormal.WalkDispatch
