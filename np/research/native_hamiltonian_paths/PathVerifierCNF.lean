import PathVerifierRows
import NPFormal.TypedCNF
import NPFormal.FiniteResolution
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PathVerifierCNF
open PathVerifierRows PermutationMatrix GadgetSubstitution

def index (n : Nat) (positive : 0<n) : WitnessEquiv (Cell n) (Fin (n*n)) :=
  (⟨Prod.swap,Prod.swap,fun _ => rfl,fun _ => rfl⟩ : WitnessEquiv (Cell n) (Cell n)).trans
    (WitnessEquiv.finProduct n n positive)

theorem index_value {n : Nat} (positive : 0<n) (v i : Fin n) :
    ((index n positive).encode (v,i)).val=i.val*n+v.val := rfl

def liveRows (g : Input) (compact : Bool) (live : 2≤g.graph.n) : Formula (Fin (g.graph.n*g.graph.n)) :=
  FiniteCNF.reindex (index g.graph.n (by omega)) (rows g compact live)

def liveCNF (g : Input) (compact : Bool) (live : 2≤g.graph.n) : CNF :=
  FiniteCNF.formula (g.graph.n*g.graph.n) (liveRows g compact live)

def liveCodec (g : Input) (compact : Bool) (live : 2≤g.graph.n) :
    WitnessEquiv (Solutions problem g) (Solutions satProblem (liveCNF g compact live)) :=
  (matrixCodec g compact live).trans
    (((FiniteCNF.curry (Fin g.graph.n) (Fin g.graph.n)).restrict _ _ (fun _ => Iff.rfl)).trans
      ((FiniteCNF.reindexWitnesses (index g.graph.n (by omega)) (rows g compact live)).trans
        (FiniteCNF.formulaWitnesses _ _)))

def hasArc (g : HamiltonianEncoding.Instance) : Bool :=
  (List.finRange g.n).any (fun u => (List.finRange g.n).any (g.adjacent u))

theorem has_arc (g : HamiltonianEncoding.Instance) : hasArc g=true ↔ ∃ u v,g.adjacent u v=true := by
  simp [hasArc,List.any_eq_true]

def sameEnds {n : Nat} (ends : Option (Fin n × Fin n)) : Bool :=
  match ends with
  | none => false
  | some (s,t) => s == t

theorem adjacent_required (g : Input) (live : 2≤g.graph.n) (w : Solutions problem g) : hasArc g.graph=true := by
  let i : Fin (g.graph.n-1) := ⟨0,by omega⟩
  exact (has_arc g.graph).mpr ⟨w.val.val (left i),w.val.val (right i),w.property.1.1 (left i) (right i) rfl⟩

theorem ends_differ (g : Input) (live : 2≤g.graph.n) (w : Solutions problem g) : sameEnds g.endpoints=false := by
  cases ends : g.endpoints with
  | none => simp [sameEnds]
  | some pair =>
    obtain ⟨s,t⟩ := pair
    have pins : atEnds (some (s,t)) (w.val : Permutation g.graph.n) := by simpa only [ends] using w.property.2
    simp only [sameEnds,beq_eq_false_iff_ne]
    intro same
    have both := pins.1.trans (same.trans pins.2.symm)
    have pos := congrArg Fin.val (w.val.property.1 _ _ both)
    change 0=g.graph.n-1 at pos
    omega

def identity (n : Nat) : Permutation n := ⟨id,fun _ _ h => h,fun v => ⟨v,rfl⟩⟩

theorem small_vertex {n : Nat} (small : n≤1) (u v : Fin n) : u=v := by
  apply Fin.ext
  have := u.isLt
  have := v.isLt
  omega

def smallWitness (g : Input) (small : g.graph.n≤1) : Solutions problem g := by
  refine ⟨identity g.graph.n,⟨?_,?_⟩,?_⟩
  · intro i j succ
    have := j.isLt
    omega
  · intro _ _ _ _ _ large
    omega
  · cases ends : g.endpoints with
    | none => simp [atEnds]
    | some pair =>
      obtain ⟨s,t⟩ := pair
      rw [atEnds]
      exact ⟨small_vertex small _ _,small_vertex small _ _⟩

def trueCNF : CNF := ⟨0,[]⟩
def falseCNF : CNF := ⟨0,[[]]⟩

theorem false_impossible (w : Solutions satProblem falseCNF) : False := by
  have bad := (PalomarBridge.satisfied_iff_all falseCNF w.val).mp w.property
  cases bad

def smallCodec (g : Input) (small : g.graph.n≤1) :
    WitnessEquiv (Solutions problem g) (Solutions satProblem trueCNF) :=
  FiniteResolution.singleton (smallWitness g small)
    (fun _ => Subtype.ext (Subtype.ext (funext fun _ => small_vertex small _ _)))
    ⟨Fin.elim0,fun j => Fin.elim0 j⟩
    (fun _ => Subtype.ext (funext fun j => Fin.elim0 j))

def output (compact : Bool) (g : Input) : CNF :=
  if live : 2≤g.graph.n then
    if hasArc g.graph && !sameEnds g.endpoints then liveCNF g compact live else falseCNF
  else trueCNF

def codec (compact : Bool) (g : Input) : WitnessEquiv (Solutions problem g) (Solutions satProblem (output compact g)) := by
  unfold output
  split
  · rename_i live
    split
    · exact liveCodec g compact live
    · rename_i dead
      refine FiniteResolution.empty (fun w => dead ?_) false_impossible
      simp [adjacent_required g live w,ends_differ g live w]
  · exact smallCodec g (by omega)

def sat (compact : Bool) : ParsimoniousReduction problem satProblem where
  map := output compact
  witnesses := codec compact

def threeSat (compact : Bool) : ParsimoniousReduction problem NumericRoutes.threeSatProblem :=
  (sat compact).trans TypedCNF.exactPrefix

end NPFormal.PathVerifierCNF
