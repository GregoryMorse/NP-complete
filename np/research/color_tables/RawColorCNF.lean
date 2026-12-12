import RawColorWords
import RawColorGates
import NPFormal.FiniteResolution
import NPFormal.MemoizedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RawColorCNF
open RawColorWords RawColorGates GadgetSubstitution FunctionalBlocks GuardedPrograms
open CircuitCosts (Cost zero falseCost)

abbrev root (p : Instance) : Nat := dimension p+1

def rail (p : Instance) : Wire (root p) := helper (dimension p) 1 0

def port (p : Instance) (v : Fin p.graph.n) (b : Fin (bits p.palette)) : Wire (root p) :=
  signedInput ⟨(index p).encode (v,b),true⟩

def base (p : Instance) : Program (dimension p) (root p) :=
  .snoc (.nil _) (BooleanCells.falseValue (dimension p))

theorem rail_eval (p : Instance) (w : Fin (dimension p) → Bool) :
    (rail p).eval ((base p).eval w)=false :=
  helper_extend (BooleanCells.falseValue _) 0 w

theorem port_eval (p : Instance) (v : Fin p.graph.n) (b : Fin (bits p.palette))
    (w : Fin (dimension p) → Bool) :
    (port p v b).eval ((base p).eval w)=w ((index p).encode (v,b)) :=
  signedInput_extend (BooleanCells.falseValue _) _ w

def domainPairs (p : Instance) (v : Fin p.graph.n) : ConstantComparison.Inputs (root p) :=
  (List.finRange (bits p.palette)).reverse.map (fun b => (port p v b,(p.palette-1).testBit b.val))

def domainJob (p : Instance) (v : Fin p.graph.n) : Job (root p) :=
  .comparison (domainPairs p v) (rail p).neg

theorem reverse_value (n : Nat) (w : Fin n → Bool) :
    ConstantComparison.value (List.ofFn w).reverse=BitCodes.encode n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ_last,List.reverse_append]
    change (w (Fin.last n)).toNat*2^((List.ofFn (fun i : Fin n => w i.castSucc)).reverse.length)+
      ConstantComparison.value (List.ofFn (fun i : Fin n => w i.castSucc)).reverse=_
    simp only [List.length_reverse,List.length_ofFn,ih,BitCodes.encode]
    cases w (Fin.last n) <;> simp [Nat.add_comm]

theorem domain_test (p : Instance) (positive : 0<p.palette) (v : Fin p.graph.n)
    (w : Fin (dimension p) → Bool) :
    (domainJob p v).test ((base p).eval w)=decide (read p w v<p.palette) := by
  let l := ConstantComparison.inputs (domainPairs p v) ((base p).eval w)
  have fst : l.map Prod.fst=(List.ofFn (fun b => w ((index p).encode (v,b)))).reverse := by
    simp [l,ConstantComparison.inputs,domainPairs,List.map_map,Function.comp_def,port_eval,List.map_reverse,
      List.finRange,List.map_ofFn]
  have snd : l.map Prod.snd=(List.ofFn (TemplateBridge.world (bits p.palette) (p.palette-1))).reverse := by
    simp [l,ConstantComparison.inputs,domainPairs,List.map_map,Function.comp_def,List.map_reverse,
      List.finRange,List.map_ofFn]
    rfl
  change (!(rail p).neg.eval ((base p).eval w) ||
      decide (ConstantComparison.value (l.map Prod.fst)≤ConstantComparison.value (l.map Prod.snd))) = _
  simp only [eval_neg,rail_eval,Bool.not_false,Bool.not_true,Bool.false_or,fst,snd,reverse_value]
  have fits : p.palette-1<2^bits p.palette := BinaryWidths.fits (p.palette-1)
  rw [BitCodes.encode_world (bits p.palette) _ fits]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change read p w v≤p.palette-1 ↔ read p w v<p.palette
  omega

def edgeJob (p : Instance) (ab : Fin p.graph.n × Fin p.graph.n) : Job (root p) :=
  .distinct ((List.finRange (bits p.palette)).map (fun b => (port p ab.1 b,port p ab.2 b)))

theorem bit_difference {n : Nat} (a b : Fin n → Bool) :
    (∃ i,a i≠b i) ↔ BitCodes.encode n a≠BitCodes.encode n b := by
  constructor
  · rintro ⟨i,ne⟩ same
    apply ne
    have sameWords := congrArg (TemplateBridge.world n) same
    rw [BitCodes.decode_encode,BitCodes.decode_encode] at sameWords
    exact congrFun sameWords i
  · intro different
    by_cases same : a=b
    · exact False.elim (different (congrArg (BitCodes.encode n) same))
    · exact Classical.not_forall.mp (fun eq => same (funext eq))

theorem edge_test (p : Instance) (ab : Fin p.graph.n × Fin p.graph.n)
    (w : Fin (dimension p) → Bool) :
    (edgeJob p ab).test ((base p).eval w)=decide (read p w ab.1≠read p w ab.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  simp [edgeJob,Job.test,List.any_map,Function.comp_def,port_eval,List.any_eq_true,RawColorWords.read,
    bit_difference]

def edges (p : Instance) : List (Fin p.graph.n × Fin p.graph.n) :=
  FiniteGraphCounts.edges p.graph.adjacent

theorem mem_edges (p : Instance) (a b : Fin p.graph.n) :
    (a,b)∈edges p ↔ a.val<b.val ∧ p.graph.adjacent a b=true := by
  simp [edges,FiniteGraphCounts.edges,PermutationMatrix.pairs,List.mem_flatMap,List.mem_map]

def useDomain (p : Instance) : Bool := decide (p.palette<2^bits p.palette)

def jobs (p : Instance) : List (Job (root p)) :=
  (if useDomain p then (List.finRange p.graph.n).map (domainJob p) else []) ++
  (edges p).map (edgeJob p)

theorem valid (p : Instance) (positive : 0<p.palette) (narrow : Bool)
    (w : Fin (dimension p) → Bool) :
    GuardedPrograms.valid (prepend (base p) (run narrow (jobs p)).script) w=true ↔ accepts p (read p w) := by
  rw [prepend_valid,(run narrow (jobs p)).test_eq]
  have within : ∀ i,read p w i<2^bits p.palette := fun i => BitCodes.encode_lt _ _
  have law : ((edges p).all (fun ab => decide (read p w ab.1≠read p w ab.2)))=true ↔
      proper p.graph (read p w) := by
    simp only [proper,List.all_eq_true,decide_eq_true_eq]
    constructor
    · exact fun h a b order adj => h (a,b) ((mem_edges p a b).mpr ⟨order,adj⟩)
    · rintro h ⟨a,b⟩ member
      obtain ⟨order,adj⟩ := (mem_edges p a b).mp member
      exact h a b order adj
  have edgeChecks : ((edges p).map (edgeJob p)).all (fun j => j.test ((base p).eval w)) =
      (edges p).all (fun ab => decide (read p w ab.1≠read p w ab.2)) := by
    simp [List.all_map,Function.comp_def,edge_test]
  have domainChecks :
      ((List.finRange p.graph.n).map (domainJob p)).all (fun j => j.test ((base p).eval w))=true ↔
      ∀ i,read p w i<p.palette := by
    simp [List.all_map,Function.comp_def,domain_test _ positive,List.all_eq_true]
  rw [jobs,List.all_append,edgeChecks]
  cases domain : useDomain p
  · have full : 2^bits p.palette≤p.palette := by
      have no : ¬p.palette<2^bits p.palette := by simpa [useDomain] using domain
      omega
    have all : ∀ i,read p w i<p.palette := fun i => Nat.lt_of_lt_of_le (within i) full
    simp only [Bool.false_eq_true,ite_false,List.all_nil,Bool.true_and,law,accepts]
    exact ⟨fun good => ⟨all,good⟩,And.right⟩
  · simp only [ite_true,Bool.and_eq_true,domainChecks,law,accepts]

structure Encoding (p : Instance) (narrow : Bool) where
  target : CNF
  witnesses : WitnessEquiv (Solutions problem p) (Solutions satProblem target)
  width : narrow=true → ∀ r∈target.clauses,r.length≤3

def live (p : Instance) (narrow : Bool) (positive : 0<p.palette) : Encoding p narrow := by
  let after := run narrow (jobs p)
  let script := prepend (base p) after.script
  let words := (rawCodec p).trans ((WitnessEquiv.refl (Fin (dimension p) → Bool)).restrict
    (fun w => accepts p (read p w)) (fun w => GuardedPrograms.valid script w=true)
    (fun w => (valid p positive narrow w).symm))
  refine ⟨output script,words.trans (MemoizedPrograms.cachedWitnesses script),?_⟩
  intro h row member
  have first : (base p).Bounded 3 := by
    refine ⟨trivial,?_⟩
    intro r belongs
    change r∈BooleanCells.falseRows _ at belongs
    simp only [BooleanCells.falseRows,List.mem_singleton] at belongs
    subst r
    change 1≤3
    decide
  have small := GuardedPrograms.width script 3 (prepend_bounded _ _ 3 first (after.width h))
  obtain ⟨raw,found,rfl⟩ := List.mem_map.mp member
  change (raw.map (fun l => (⟨l.var,l.positive⟩ : Literal after.dim))).length≤3
  rw [List.length_map]
  exact small raw found

def emptyCNF (trueCase : Bool) : CNF := ⟨0,if trueCase then [] else [[]]⟩

theorem empty_width (trueCase : Bool) : ∀ row∈(emptyCNF trueCase).clauses,row.length≤3 := by
  intro row belongs
  cases trueCase
  · change row∈([[]] : List (List (Literal 0))) at belongs
    obtain rfl := List.mem_singleton.mp belongs
    decide
  · cases belongs

theorem rejected (w : Solutions satProblem (emptyCNF false)) : False := by
  have ok : (emptyCNF false).Satisfied w.val := w.property
  have bad := ok ⟨0,by decide⟩
  simp [clauseValues,emptyCNF] at bad

def reject (p : Instance) (narrow : Bool) (no : Solutions problem p → False) : Encoding p narrow :=
  ⟨emptyCNF false,FiniteResolution.empty no rejected,fun _ => empty_width false⟩

def emptyCase (p : Instance) (narrow : Bool) (h : p.graph.n=0) : Encoding p narrow := by
  have vacant (i : Fin p.graph.n) : False := by have fit := i.isLt; omega
  let only : Solutions problem p :=
    ⟨fun _ => 0,fun i => (vacant i).elim,fun i => (vacant i).elim⟩
  let none : Solutions satProblem (emptyCNF true) := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  exact ⟨emptyCNF true,FiniteResolution.singleton only
    (fun _ => Subtype.ext (funext fun i => (vacant i).elim)) none
    (fun _ => Subtype.ext (funext fun i => Fin.elim0 i)), fun _ => empty_width true⟩

def build (p : Instance) (narrow : Bool) : Encoding p narrow :=
  if empty : p.graph.n=0 then emptyCase p narrow empty
  else if zero : p.palette=0 then reject p narrow (fun w => by
    have cap := w.property.1 ⟨0,Nat.zero_lt_of_ne_zero empty⟩
    rw [zero] at cap
    exact Nat.not_lt_zero _ cap)
  else if short : p.palette<p.graph.n ∧ Complete p.graph then
    reject p narrow (fun w => Nat.not_le_of_lt short.1 (complete_palette p short.2 w))
  else live p narrow (Nat.zero_lt_of_ne_zero zero)

def sat : ParsimoniousReduction problem satProblem where
  map p := (build p false).target
  witnesses p := (build p false).witnesses

def threeSat : ParsimoniousReduction problem NumericRoutes.threeSatProblem where
  map p := ⟨(build p true).target,(build p true).width rfl⟩
  witnesses p := (build p true).witnesses

theorem live_shape (p : Instance) (narrow : Bool) (positive : 0<p.palette) :
    let c := falseCost.add (total narrow (jobs p))
    let f := (live p narrow positive).target
    f.n=dimension p+c.helpers ∧ f.clauses.length=c.clauses ∧ (f.clauses.map List.length).sum=c.occurrences := by
  let r := run narrow (jobs p)
  let s := prepend (base p) r.script
  have lens : (output s).clauses.map List.length=(rows s).map List.length := by
    simp [output,FiniteCNF.formula,List.map_map,Function.comp_def]
  have fcount : (output s).clauses.length=(rows s).length := by
    simpa only [List.length_map] using congrArg List.length lens
  have costs := prepend_parameters (base p) r.script
  have dims := r.sizes
  change r.dim=_ ∧ (output s).clauses.length=_ ∧ ((output s).clauses.map List.length).sum=_
  refine ⟨?_,?_,?_⟩
  · simpa [root,falseCost,TableScript.Cost.add,Nat.add_assoc] using dims.1
  · rw [fcount,costs.1,dims.2.1]
    rfl
  · rw [lens,costs.2,dims.2.2]
    rfl

end NPFormal.RawColorCNF
