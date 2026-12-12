import NormalizedColorTape
import PartitionOneHotDomains
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NormalizedColorPrefix
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open NormalizedColorTape
open RawColorWords (Instance dimension)

def seed (p : Instance) (narrow : Bool) : RawTape p narrow := by
  let first := RawColorCNF.base p
  let after := RawColorGates.run narrow (RawColorCNF.jobs p)
  have size : first.Bounded 3 := by
    refine ⟨trivial,?_⟩
    intro r belongs
    change r∈BooleanCells.falseRows _ at belongs
    obtain rfl := List.mem_singleton.mp belongs
    change 1≤3
    decide
  refine ⟨after.dim,prepend first after.script,liftLiteral after.script (RawColorCNF.rail p),[],by simp,?_,
    fun h => prepend_bounded _ _ 3 size (after.width h)⟩
  intro w
  change (liftLiteral after.script (RawColorCNF.rail p)).eval
    ((program (prepend first after.script)).eval w)=false
  rw [prepend_program,Program.concat_eval,liftLiteral_eval]
  exact RawColorCNF.rail_eval p w

def rootGuard (p : Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) : RawTape p narrow :=
  append s (.constrain (.pure (.nil s.dim)) ((row p s v).map (fun b => [b.neg]))) (fun _ => by
    refine ⟨trivial,?_⟩
    intro r belongs
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp belongs
    change 1≤3
    decide)

theorem root_valid (p : Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) (w : Input p) :
    valid (rootGuard p s v).script w=true ↔ valid s.script w=true ∧ RawColorWords.read p w v=0 := by
  change valid (concat s.script (.constrain (.pure (.nil s.dim)) ((row p s v).map (fun b => [b.neg])))) w=true ↔ _
  rw [concat_valid,Bool.and_eq_true]
  apply and_congr_right'
  have h := NormalizedWordGates.zero_value (NormalizedWordGates.bits (row p s v) (s.world w))
  change _ ↔ NormalizedWordGates.number (row p s v) (s.world w)=0 at h
  rw [row_number] at h
  refine Iff.trans ?_ h
  change evaluate .cnf ((row p s v).map (fun b => [b.neg])) (s.world w)=true ↔ _
  simp [evaluate,rowTruth,NormalizedWordGates.bits,List.all_map,List.any_map,List.all_eq_true,Function.comp_def]

theorem root_history (p : Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) (w : Input p) :
    (rootGuard p s v).history w=s.history w := by
  unfold rootGuard
  exact append_history _ _ _ _

def checkVertex (p : Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) : RawTape p narrow :=
  if v.val=0 then s else guard p s v

def step (p : Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) : RawTape p narrow :=
  let after := checkVertex p s v
  if v.val+1<p.graph.n then remember p after v else after

theorem step_valid (p : Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) (w : Input p) :
    valid (step p s v).script w=true ↔ valid s.script w=true ∧
      (0<v.val → RawColorWords.read p w v=0 ∨ RawColorWords.read p w v∈s.history w) := by
  have stable : valid (step p s v).script w=valid (checkVertex p s v).script w := by
    by_cases more : v.val+1<p.graph.n
    · have h : step p s v=remember p (checkVertex p s v) v := ite_eq_left more
      rw [h]
      exact remember_valid p (checkVertex p s v) v w
    · have h : step p s v=checkVertex p s v := ite_eq_right more
      rw [h]
  rw [stable]
  by_cases first : v.val=0
  · have skip : checkVertex p s v=s := ite_eq_left first
    rw [skip]
    simp [first]
  · have hit : checkVertex p s v=guard p s v := ite_eq_right first
    rw [hit,guard_valid]
    simp [Nat.pos_of_ne_zero first]

theorem step_history (p : Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) (w : Input p)
    (more : v.val+1<p.graph.n) : (step p s v).history w=s.history w++[RawColorWords.read p w v+1] := by
  rw [step,ite_eq_left more,remember_history]
  unfold checkVertex
  split
  · rfl
  · rw [guard_history]

def run (p : Instance) {narrow : Bool} (s : RawTape p narrow) : Nat → RawTape p narrow
  | 0 => s
  | k+1 => if fit : k<p.graph.n then step p (run p s k) ⟨k,fit⟩ else run p s k

theorem seen (p : Instance) {narrow : Bool} (s : RawTape p narrow) (w : Input p)
    (start : s.history w=[]) (count : Nat) (fit : count<p.graph.n) (a : Nat) :
    a∈(run p s count).history w ↔ ∃ j : Fin p.graph.n,j.val<count ∧ RawColorWords.read p w j+1=a := by
  induction count with
  | zero => simp [run,start]
  | succ k ih =>
    have lower : k<p.graph.n := by omega
    rw [run,dite_eq_left lower,step_history _ _ _ _ fit,List.mem_append,ih lower,List.mem_singleton]
    constructor
    · intro h
      rcases h with ⟨j,prior,eq⟩ | last
      · exact ⟨j,by omega,eq⟩
      · exact ⟨⟨k,lower⟩,Nat.lt_succ_self k,last.symm⟩
    · rintro ⟨j,prior,eq⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ prior) with before | last
      · exact .inl ⟨j,before,eq⟩
      · have same : j=⟨k,lower⟩ := Fin.ext last
        exact .inr ((congrArg (fun u => RawColorWords.read p w u+1) same).symm.trans eq).symm

def predecessor (p : Instance) (w : Input p) (i : Fin p.graph.n) : Prop :=
  RawColorWords.read p w i=0 ∨ ∃ j : Fin p.graph.n,j.val<i.val ∧ RawColorWords.read p w j+1=RawColorWords.read p w i

theorem checked (p : Instance) {narrow : Bool} (s : RawTape p narrow) (w : Input p)
    (start : s.history w=[]) (count : Nat) (fit : count≤p.graph.n) :
    valid (run p s count).script w=true ↔ valid s.script w=true ∧
      ∀ i : Fin p.graph.n,i.val<count → 0<i.val → predecessor p w i := by
  induction count with
  | zero => simp [run]
  | succ k ih =>
    have lower : k<p.graph.n := by omega
    rw [run,dite_eq_left lower,step_valid,ih (Nat.le_of_lt lower),seen p s w start k lower]
    constructor
    · rintro ⟨⟨base,old⟩,last⟩
      refine ⟨base,fun i before nonzero => ?_⟩
      by_cases existsAlready : i.val<k
      · exact old i existsAlready nonzero
      · have same : i=⟨k,lower⟩ := Fin.ext (show i.val=k by omega)
        subst i
        exact last nonzero
    · rintro ⟨base,checks⟩
      exact ⟨⟨base,fun i lt nonzero => checks i (Nat.lt_trans lt (Nat.lt_succ_self k)) nonzero⟩,
        fun nonzero => checks ⟨k,lower⟩ (Nat.lt_succ_self _) nonzero⟩

def compile (p : Instance) (narrow : Bool) (nonempty : 0<p.graph.n) : RawTape p narrow :=
  run p (rootGuard p (seed p narrow) ⟨0,nonempty⟩) p.graph.n

theorem valid (p : Instance) (narrow : Bool) (nonempty : 0<p.graph.n) (positive : 0<p.palette) (w : Input p) :
    GuardedPrograms.valid (compile p narrow nonempty).script w=true ↔
      RawColorWords.accepts p (RawColorWords.read p w) ∧ CliquePartitionWords.Growth (RawColorWords.read p w) := by
  let root : Fin p.graph.n := ⟨0,nonempty⟩
  let s := rootGuard p (seed p narrow) root
  have start : s.history w=[] := (root_history _ _ _ _).trans rfl
  unfold compile
  rw [checked p s w start p.graph.n (Nat.le_refl _),root_valid]
  change (GuardedPrograms.valid (prepend (RawColorCNF.base p) (RawColorGates.run narrow (RawColorCNF.jobs p)).script) w=true ∧ _) ∧ _ ↔ _
  rw [RawColorCNF.valid p positive narrow w,PartitionOneHotDomains.predecessor]
  constructor
  · rintro ⟨⟨source,first⟩,checks⟩
    refine ⟨source,fun i => ?_⟩
    by_cases zero : i.val=0
    · have eq : i=root := Fin.ext zero
      exact .inl (eq.symm ▸ first)
    · exact checks i i.isLt (Nat.pos_of_ne_zero zero)
  · rintro ⟨source,grows⟩
    refine ⟨⟨source,?_⟩,fun i _ _ => grows i⟩
    rcases grows root with zero | ⟨j,prior,_⟩
    · exact zero
    · exact False.elim (Nat.not_lt_zero _ prior)

end NPFormal.NormalizedColorPrefix
