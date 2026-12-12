import PartitionOneHotRows
import PartitionBinaryCNF
import NPFormal.ClausePrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionOneHotCNF
open CliquePartitionWords PartitionDomains PartitionOneHotDomains
open GadgetSubstitution GuardedPrograms
open PartitionBinaryCNF (Encoding cap reject emptyGraphCase cap_zero_rejects oneBlock edges edgelessCase)

def constraints (p : CliquePartitionWords.Instance) (k : Nat) : Formula (Fin (fields p.graph.n k)) :=
  PartitionOneHotRows.growth k ++ PartitionOneHotRows.edgeRows p k

def counter (narrow compact : Bool) (_ : Nat) : Bool := narrow || compact

def stage (p : CliquePartitionWords.Instance) (k : Nat) (narrow compact : Bool) :
    PrefixClauses.Result (fields p.graph.n k) :=
  VariableOneHot.sequence (counter narrow compact) (PartitionOneHotDomains.rows p.graph.n k)

def script (p : CliquePartitionWords.Instance) (k : Nat) (narrow compact : Bool) :
    PrefixClauses.Result (fields p.graph.n k) :=
  ClausePrograms.run narrow (constraints p k) (stage p k narrow compact)

abbrev View (p : CliquePartitionWords.Instance) (k : Nat) := OneHotTables.view (table p.graph.n k)

def Checks (p : CliquePartitionWords.Instance) (k : Nat) :=
  {w : View p k // evaluate .cnf (constraints p k) w.val=true}

theorem valid (p : CliquePartitionWords.Instance) (k : Nat) (narrow compact : Bool) (w : Bits p.graph.n k) :
    GuardedPrograms.valid (script p k narrow compact).script w=true ↔
      (∀ i,PermutationMatrix.ExactlyOne (fun j => w (OneHotTables.position (table p.graph.n k) i j))) ∧
      evaluate .cnf (constraints p k) w=true := by
  rw [script,ClausePrograms.run_valid,stage,VariableOneHot.valid_eq,Bool.and_eq_true,rows_iff]

def checksToScript (p : CliquePartitionWords.Instance) (k : Nat) (narrow compact : Bool) :
    WitnessEquiv (Checks p k) {w : Bits p.graph.n k // GuardedPrograms.valid (script p k narrow compact).script w=true} where
  encode w := ⟨w.val.val,(valid p k narrow compact _).mpr ⟨w.val.property,w.property⟩⟩
  decode w := let good := (valid p k narrow compact _).mp w.property; ⟨⟨w.val,good.1⟩,good.2⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def boundedWords (p : CliquePartitionWords.Instance) (nonnegative : 0≤p.bound) :
    WitnessEquiv (Solutions problem p) {w : DomainWord p.graph.n (cap p) // Growth w.val ∧ Compatible p.graph w.val} where
  encode w := ⟨⟨w.val,fun i => List.mem_range.mpr (in_domain w.property.2.2.1
    ((cap_iff _ w.property.2.2.1 _).mpr w.property.2.1) i)⟩,w.property.2.2⟩
  decode w := ⟨w.val.val,nonnegative,fun i => Nat.lt_of_lt_of_le (List.mem_range.mp (w.val.property i))
    (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)),w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem relation (p : CliquePartitionWords.Instance) (k : Nat) (w : DomainWord p.graph.n k) :
    evaluate .cnf (constraints p k) (PartitionOneHotRows.tapeBits w)=true ↔ Growth w.val ∧ Compatible p.graph w.val := by
  change ((PartitionOneHotRows.growth k ++ PartitionOneHotRows.edgeRows p k).all _)=true ↔ _
  rw [List.all_append,Bool.and_eq_true]
  exact and_congr (PartitionOneHotRows.grow w) (PartitionOneHotRows.compatible p k w)

def codec (p : CliquePartitionWords.Instance) (narrow compact : Bool) (nonnegative : 0≤p.bound) :
    WitnessEquiv (Solutions problem p) (Solutions satProblem (output (script p (cap p) narrow compact).script)) :=
  (boundedWords p nonnegative).trans
    (((OneHotTables.words (table p.graph.n (cap p))).restrict _ _ (fun w => (relation p _ w).symm)).trans
      ((checksToScript p (cap p) narrow compact).trans (MemoizedPrograms.cachedWitnesses _)))

theorem row_width (arities : List Nat) : (VariableOneHot.totalCost (fun _ => true) arities).width≤3 := by
  induction arities with
  | nil => decide
  | cons d rest ih => exact Nat.max_le.mpr ⟨Nat.min_le_left 3 d,ih⟩

theorem width_three (p : CliquePartitionWords.Instance) (k : Nat) (compact : Bool) :
    ClauseCosts.width (GuardedPrograms.rows (script p k true compact).script)≤3 := by
  rw [script,ClausePrograms.run_width]
  refine Nat.max_le.mpr ⟨?_,?_⟩
  · have size := VariableOneHot.sequence_cost (fun _ => true) (PartitionOneHotDomains.rows p.graph.n k)
    exact Nat.le_trans (Nat.le_of_eq size.2.2.2) (row_width _)
  · let rs := constraints p k
    change (rs.map (fun row => min 3 row.length)).foldr Nat.max 0≤3
    induction rs with
    | nil => exact Nat.zero_le 3
    | cons row rest ih => exact Nat.max_le.mpr ⟨Nat.min_le_left 3 row.length,ih⟩

def live (p : CliquePartitionWords.Instance) (narrow compact : Bool) (nonnegative : 0≤p.bound) : Encoding p narrow := by
  let s := (script p (cap p) narrow compact).script
  refine ⟨output s,codec p narrow compact nonnegative,?_⟩
  intro flag row member
  subst narrow
  obtain ⟨signed,seen,rfl⟩ := List.mem_map.mp member
  change (signed.map (fun l => (⟨l.var,l.positive⟩ : Literal (script p (cap p) true compact).dimension))).length≤3
  rw [List.length_map]
  exact (ClauseCosts.width_le _ _).mp (width_three p _ compact) signed seen

def build (p : CliquePartitionWords.Instance) (narrow compact : Bool) : Encoding p narrow :=
  if sign : p.bound<0 then reject p narrow (negative_empty p sign)
  else
    let nonnegative := Int.le_of_not_gt sign
    if empty : p.graph.n=0 then emptyGraphCase p narrow nonnegative empty
    else if zero : cap p=0 then reject p narrow (cap_zero_rejects p empty zero)
    else if one : cap p=1 then oneBlock p narrow nonnegative one
    else if none : edges p.graph=[] then edgelessCase p narrow nonnegative none
    else live p narrow compact nonnegative

def sat (compact : Bool) : ParsimoniousReduction problem satProblem where
  map p := (build p false compact).target
  witnesses p := (build p false compact).witnesses

def three : ParsimoniousReduction problem NumericRoutes.threeSatProblem where
  map p := ⟨(build p true true).target,(build p true true).width rfl⟩
  witnesses p := (build p true true).witnesses

theorem live_costs (p : CliquePartitionWords.Instance) (k : Nat) (narrow compact : Bool) :
    let base := VariableOneHot.totalCost (counter narrow compact) ((PartitionOneHotDomains.rows p.graph.n k).map List.length)
    let c := constraints p k
    let transfers := ClausePrograms.helpers narrow c
    let r := script p k narrow compact
    r.dimension=fields p.graph.n k+base.helpers+transfers ∧
      (GuardedPrograms.rows r.script).length=base.clauses+c.length+3*transfers ∧
      ((GuardedPrograms.rows r.script).map List.length).sum=base.occurrences+(c.map List.length).sum+6*transfers ∧
      ClauseCosts.width (GuardedPrograms.rows r.script)=max base.width (ClausePrograms.maximum narrow c) := by
  have base := VariableOneHot.sequence_cost (counter narrow compact) (PartitionOneHotDomains.rows p.graph.n k)
  have costs := ClausePrograms.run_parameters narrow (constraints p k) (stage p k narrow compact)
  have width := ClausePrograms.run_width narrow (constraints p k) (stage p k narrow compact)
  obtain ⟨h,c,l,s⟩ := base
  simp only [stage] at costs width
  dsimp only [script,stage]
  refine ⟨costs.1.trans (congrArg (· + _) h),costs.2.1.trans ?_,costs.2.2.trans ?_,width.trans ?_⟩
  · rw [c]
  · rw [l]
  · rw [s]

end NPFormal.PartitionOneHotCNF
