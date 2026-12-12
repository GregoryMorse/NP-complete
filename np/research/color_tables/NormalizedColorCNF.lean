import NormalizedColorPrefix
import NormalizedColorLayout
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NormalizedColorCNF
open CliquePartitionWords GadgetSubstitution GuardedPrograms

def raw (p : Coloring) : RawColorWords.Instance := ⟨p.graph,NormalizedColorLayout.cap p⟩

theorem colored (p : Coloring) (w : Word p.graph.n) :
    colorValid p w ↔ RawColorWords.accepts (raw p) w ∧ Growth w := by
  rw [NormalizedColorLayout.capped_colors p w]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

def rawWitness (p : Coloring) (w : Solutions colorProblem p) : Solutions RawColorWords.problem (raw p) :=
  ⟨w.val,((colored p w.val).mp w.property).1⟩

def inputs (p : Coloring) : WitnessEquiv (Solutions colorProblem p)
    {w : NormalizedColorTape.Input (raw p) // RawColorWords.accepts (raw p) (RawColorWords.read (raw p) w) ∧
      Growth (RawColorWords.read (raw p) w)} where
  encode w := by
    let b := RawColorWords.write (raw p) w.val
    have same : RawColorWords.read (raw p) b=w.val := funext (RawColorWords.read_write _ (rawWitness p w))
    exact ⟨b,by rw [same]; exact (colored p w.val).mp w.property⟩
  decode w := ⟨RawColorWords.read (raw p) w.val,(colored p _).mpr w.property⟩
  decode_encode w := by
    apply Subtype.ext
    change RawColorWords.read (raw p) (RawColorWords.write (raw p) w.val)=w.val
    exact funext (RawColorWords.read_write _ (rawWitness p w))
  encode_decode w := Subtype.ext (RawColorWords.write_read _ _)

structure Encoding (p : Coloring) (narrow : Bool) where
  target : CNF
  witnesses : WitnessEquiv (Solutions colorProblem p) (Solutions satProblem target)
  width : narrow=true → ∀ r∈target.clauses,r.length≤3

def live (p : Coloring) (narrow : Bool) (nonempty : 0<p.graph.n) (positive : 0<(raw p).palette) : Encoding p narrow := by
  let t := NormalizedColorPrefix.compile (raw p) narrow nonempty
  let adjust := (WitnessEquiv.refl (NormalizedColorTape.Input (raw p))).restrict
    (fun w => RawColorWords.accepts (raw p) (RawColorWords.read (raw p) w) ∧ Growth (RawColorWords.read (raw p) w))
    (fun w => GuardedPrograms.valid t.script w=true)
    (fun w => (NormalizedColorPrefix.valid (raw p) narrow nonempty positive w).symm)
  let witness := (inputs p).trans adjust
  refine ⟨output t.script,witness.trans (MemoizedPrograms.cachedWitnesses _),?_⟩
  intro flag row member
  obtain ⟨before,seen,rfl⟩ := List.mem_map.mp member
  change (before.map (fun l => (⟨l.var,l.positive⟩ : Literal t.dim))).length≤3
  rw [List.length_map]
  exact GuardedPrograms.width _ _ (t.bounded flag) before seen

def reject (p : Coloring) (narrow : Bool) (impossible : Solutions RawColorWords.problem (raw p) → False) : Encoding p narrow :=
  ⟨RawColorCNF.emptyCNF false,FiniteResolution.empty (fun w => impossible (rawWitness p w)) RawColorCNF.rejected,
    fun _ => RawColorCNF.empty_width false⟩

def emptyCase (p : Coloring) (narrow : Bool) (empty : p.graph.n=0) : Encoding p narrow := by
  let q := RawColorCNF.emptyCase (raw p) narrow empty
  let cast := (WitnessEquiv.refl (Word p.graph.n)).restrict _ _ (fun w => by
    change colorValid p w ↔ RawColorWords.accepts (raw p) w
    rw [colored]
    exact ⟨And.left,fun h => ⟨h,fun i => False.elim (by have fit := i.isLt; omega)⟩⟩)
  exact ⟨q.target,cast.trans q.witnesses,q.width⟩

def build (p : Coloring) (narrow : Bool) : Encoding p narrow :=
  if empty : p.graph.n=0 then emptyCase p narrow empty
  else if zero : (raw p).palette=0 then reject p narrow (fun w => by
    have h := w.property.1 ⟨0,Nat.zero_lt_of_ne_zero empty⟩
    rw [zero] at h
    exact Nat.not_lt_zero _ h)
  else if short : (raw p).palette<p.graph.n ∧ RawColorWords.Complete p.graph then
    reject p narrow (fun w => Nat.not_le_of_lt short.1 (RawColorWords.complete_palette (raw p) short.2 w))
  else live p narrow (Nat.zero_lt_of_ne_zero empty) (Nat.zero_lt_of_ne_zero zero)

def sat : ParsimoniousReduction colorProblem satProblem where
  map p := (build p false).target
  witnesses p := (build p false).witnesses

def three : ParsimoniousReduction colorProblem NumericRoutes.threeSatProblem where
  map p := ⟨(build p true).target,(build p true).width rfl⟩
  witnesses p := (build p true).witnesses

def fixedThree : Problem :=
  ⟨SymmetricGraphs.Instance,fun g => Word g.n,fun g w => colorValid ⟨g,3⟩ w⟩

def includeThree : ParsimoniousReduction fixedThree colorProblem := ⟨fun g => ⟨g,3⟩,fun _ => WitnessEquiv.refl _⟩

def fixedSat : ParsimoniousReduction fixedThree satProblem := includeThree.trans sat

def fixedWidthThree : ParsimoniousReduction fixedThree NumericRoutes.threeSatProblem := includeThree.trans three

end NPFormal.NormalizedColorCNF
