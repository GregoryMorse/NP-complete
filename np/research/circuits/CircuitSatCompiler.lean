import CircuitGateCompiler
import NPFormal.TypedCNF
import NPFormal.FiniteResolution
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CircuitSatCompiler
open BooleanCircuitModel CircuitReachability CircuitGateBlocks CircuitGateCompiler
open GadgetSubstitution FunctionalBlocks

structure State (n first : Nat) (marked : List Nat) (narrow reserved : Bool) where
  dim : Nat
  program : Program n dim
  wire : ∀ i, i<first → i∈marked → Signed (Fin dim)
  falseWire : reserved=true → Signed (Fin dim)
  bounded : narrow=true → Program.Bounded program 3

structure State.Agrees {n first : Nat} {marked : List Nat} {narrow reserved : Bool}
    (s : State n first marked narrow reserved) (raw : (Fin n → Bool) → List Bool) : Prop where
  length : ∀ x,(raw x).length=first
  wire : ∀ x i h m,(s.wire i h m).eval (s.program.eval x)=BooleanCircuitModel.read (raw x) i
  falseWire : ∀ x h,(s.falseWire h).eval (s.program.eval x)=false

def start (n : Nat) (marked : List Nat) (narrow reserved : Bool) : State n n marked narrow reserved :=
  match reserved with
  | false => ⟨n,.nil n,fun i h _ => ⟨⟨i,h⟩,true⟩,fun h => (Bool.noConfusion h),fun _ => trivial⟩
  | true => ⟨n+1,.snoc (.nil n) (BooleanCells.falseValue n),fun i h _ => signedInput ⟨⟨i,h⟩,true⟩,
      fun _ => helper n 1 0,fun _ => ⟨trivial,BooleanCells.false_width n⟩⟩

theorem start_agrees (n : Nat) (marked : List Nat) (narrow reserved : Bool) :
    (start n marked narrow reserved).Agrees BooleanCircuitModel.assignment := by
  constructor
  · intro x
    exact List.length_ofFn
  · intro x i h m
    cases reserved
    · exact (read_assignment x ⟨i,h⟩).symm
    · change (signedInput ⟨⟨i,h⟩,true⟩).eval (extend (BooleanCells.falseValue n) x) = _
      rw [signedInput_extend]
      exact (read_assignment x ⟨i,h⟩).symm
  · intro x h
    cases reserved
    · contradiction
    · simp [start,Program.eval,BooleanCells.falseValue,BooleanCells.values]

def setWire {N first : Nat} {marked : List Nat} (old : ∀ i,i<first → i∈marked → Signed (Fin N))
    (next : first∈marked → Signed (Fin N)) (i : Nat) (bound : i<first+1) (found : i∈marked) : Signed (Fin N) :=
  if h : i<first then old i h found else next ((show i=first by omega) ▸ found)

theorem read_next (raw : List Bool) (value : Bool) (first : Nat) (len : raw.length=first) :
    BooleanCircuitModel.read (raw++[value]) first=value := by
  unfold BooleanCircuitModel.read
  rw [List.getElem?_append_right (by omega)]
  simp [len]

def extendState {n first : Nat} {marked : List Nat} {narrow reserved : Bool}
    (s : State n first marked narrow reserved) (f : Fragment s.dim narrow) :
    State n (first+1) marked narrow reserved :=
    ⟨f.dim,s.program.concat f.program,
      setWire (fun i h m => f.program.liftLiteral (s.wire i h m)) (fun _ => f.output),
      fun h => f.program.liftLiteral (s.falseWire h),
      fun h => Program.concat_bounded s.program f.program 3 (s.bounded h) (f.bounded h)⟩

def skipState {n first : Nat} {marked : List Nat} {narrow reserved : Bool}
    (s : State n first marked narrow reserved) (dead : first∉marked) :
    State n (first+1) marked narrow reserved :=
  ⟨s.dim,s.program,setWire s.wire (fun h => (dead h).elim),s.falseWire,s.bounded⟩

def step {n first : Nat} {marked : List Nat} {narrow reserved : Bool}
    (s : State n first marked narrow reserved) (g : Gate) (scopeOk : g.scoped first=true)
    (closed : first∈marked → ∀ i∈g.arguments,i∈marked)
    (hasConst : first∈marked → needsConstant g=true → reserved=true) :
    State n (first+1) marked narrow reserved :=
  if live : first∈marked then
    extendState s (gate narrow g (fun i h => s.wire i ((scoped_iff g first).mp scopeOk i h) (closed live i h))
      (fun h => s.falseWire (hasConst live h)))
  else
    skipState s live

def pushRaw {n : Nat} (raw : (Fin n → Bool) → List Bool) (g : Gate)
    (x : Fin n → Bool) : List Bool :=
  raw x ++ [g.value (BooleanCircuitModel.read (raw x))]

theorem step_agrees {n first : Nat} {marked : List Nat} {narrow reserved : Bool}
    (s : State n first marked narrow reserved) (raw : (Fin n → Bool) → List Bool)
    (agrees : s.Agrees raw) (g : Gate) (scopeOk : g.scoped first=true)
    (closed : first∈marked → ∀ i∈g.arguments,i∈marked)
    (hasConst : first∈marked → needsConstant g=true → reserved=true) :
    (step s g scopeOk closed hasConst).Agrees (pushRaw raw g) := by
  have preserved : ∀ x i,i<first →
      BooleanCircuitModel.read (pushRaw raw g x) i=BooleanCircuitModel.read (raw x) i := by
    intro x i h
    exact read_before _ _ _ (by rw [agrees.length]; exact h)
  by_cases live : first∈marked
  · rw [step,dite_eq_left live]
    constructor
    · intro x
      simp [pushRaw,agrees.length]
    · intro x i h m
      simp only [extendState]
      rw [Program.concat_eval,setWire]
      split
      · rename_i old
        rw [Program.liftLiteral_eval,preserved x i old]
        exact agrees.wire x i old m
      · rename_i fresh
        have hi : i=first := by omega
        subst i
        change _ = BooleanCircuitModel.read (raw x++[_]) first
        rw [read_next _ _ _ (agrees.length x)]
        exact gate_value narrow g _ _ _ _ (fun j hj => agrees.wire x j _ _)
          (fun hc => agrees.falseWire x (hasConst live hc))
    · intro x h
      simp only [extendState]
      rw [Program.concat_eval,Program.liftLiteral_eval]
      exact agrees.falseWire x h
  · rw [step,dite_eq_right live]
    constructor
    · intro x
      simp [pushRaw,agrees.length]
    · intro x i h m
      simp only [skipState]
      have old : i<first := Nat.lt_of_le_of_ne (by omega) (fun same => live (same ▸ m))
      rw [setWire,dite_eq_left old,preserved x i old]
      exact agrees.wire x i old m
    · exact agrees.falseWire

def run {n first : Nat} {marked : List Nat} {narrow reserved : Bool}
    (s : State n first marked narrow reserved) (gs : List Gate)
    (ordered : wellFormed first gs=true) (closed : Closed first gs marked)
    (reservation : reserve first marked gs=true → reserved=true) :
    State n (first+gs.length) marked narrow reserved :=
  match gs with
  | [] => s
  | g::gs =>
    let fit := Bool.and_eq_true_iff.mp ordered
    let next := step s g fit.1 closed.1 (fun live h => reservation (marked_constant_reserved first marked g gs live h))
    let final := run next gs fit.2 closed.2 (fun h => reservation (later_reserved first marked g gs h))
    ⟨final.dim,final.program,fun i h m => final.wire i (by simp only [List.length_cons] at h; omega) m,
      final.falseWire,final.bounded⟩

theorem run_agrees {n first : Nat} {marked : List Nat} {narrow reserved : Bool}
    (s : State n first marked narrow reserved) (raw : (Fin n → Bool) → List Bool)
    (agrees : s.Agrees raw) (gs : List Gate) (ordered : wellFormed first gs=true)
    (closed : Closed first gs marked) (reservation : reserve first marked gs=true → reserved=true) :
    (run s gs ordered closed reservation).Agrees (fun x => execute (raw x) gs) := by
  induction gs generalizing first raw with
  | nil => exact agrees
  | cons g gs ih =>
    have fit := Bool.and_eq_true_iff.mp ordered
    have tail := ih (step s g fit.1 closed.1 _) (pushRaw raw g)
      (step_agrees s raw agrees g fit.1 closed.1
        (fun live h => reservation (marked_constant_reserved first marked g gs live h)))
      fit.2 closed.2 (fun h => reservation (later_reserved first marked g gs h))
    refine ⟨?_,fun x i _ m => tail.wire x i _ m,tail.falseWire⟩
    intro x
    have len := tail.length x
    change (execute (pushRaw raw g x) gs).length = first+(gs.length+1)
    omega

abbrev markedFor (p : Circuit) (out : Nat) := close p.inputs p.gates [out]

def forOutput (p : Circuit) (out : Nat) (narrow : Bool) :
    State p.inputs (p.inputs+p.gates.length) (markedFor p out) narrow
      (reserve p.inputs (markedFor p out) p.gates) :=
  let marked := markedFor p out
  run (start p.inputs marked narrow (reserve p.inputs marked p.gates)) p.gates p.ordered
    (CircuitReachability.closed p.inputs p.gates [out] p.ordered) id

theorem root_marked (p : Circuit) (out : Nat) : out∈markedFor p out :=
  roots_included p.inputs p.gates [out] (List.mem_singleton_self _)

theorem for_output_agrees (p : Circuit) (out : Nat) (narrow : Bool) :
    (forOutput p out narrow).Agrees (fun x => execute (assignment x) p.gates) :=
  run_agrees _ _ (start_agrees _ _ _ _) _ _ _ _

def assertion (p : Circuit) (out : Nat) (fit : out<p.inputs+p.gates.length) (narrow : Bool) :
    GuardedPrograms.Script p.inputs (forOutput p out narrow).dim :=
  let s := forOutput p out narrow
  .constrain (.pure s.program) [[s.wire out fit (root_marked p out)]]

theorem assertion_value (p : Circuit) (out : Nat) (fit : out<p.inputs+p.gates.length) (narrow : Bool)
    (x : Fin p.inputs → Bool) : GuardedPrograms.valid (assertion p out fit narrow) x =
      BooleanCircuitModel.read (execute (assignment x) p.gates) out := by
  simp only [assertion,GuardedPrograms.valid,GuardedPrograms.guards,GuardedPrograms.program,
    evaluate,List.nil_append,List.all_cons,List.all_nil,Bool.and_true,rowTruth,List.map_cons,List.map_nil,
    List.any_cons,List.any_nil,Bool.or_false,id_eq]
  exact (for_output_agrees p out narrow).wire x out fit (root_marked p out)

def output (narrow : Bool) (p : Circuit) : CNF :=
  match h : p.output with
  | .constant false => ⟨0,[[]]⟩
  | .constant true => ⟨p.inputs,[]⟩
  | .node out => GuardedPrograms.output (assertion p out (by
      have fit := p.output_safe
      simp [h,Output.scoped] at fit
      exact fit) narrow)

def reduction (narrow : Bool) : ParsimoniousReduction problem satProblem where
  map := output narrow
  witnesses p := by
    change WitnessEquiv (Solutions problem p) (Solutions satProblem (output narrow p))
    unfold output
    split
    · rename_i h
      apply FiniteResolution.empty
      · intro w
        have good := w.property
        simp [problem,accepts,Output.value,h] at good
      · intro w
        have good := (PalomarBridge.satisfied_iff_all ⟨0,[[]]⟩ w.val).mp w.property
        simp at good
    · rename_i h
      apply (WitnessEquiv.refl (Fin p.inputs → Bool)).restrict
      intro x
      change accepts p x=true ↔ (⟨p.inputs,[]⟩ : CNF).Satisfied x
      simp [accepts,h,Output.value,PalomarBridge.satisfied_iff_all]
    · rename_i out h
      refine ((WitnessEquiv.refl (Fin p.inputs → Bool)).restrict _ _ (fun x => ?_)).trans
        (GuardedPrograms.ordinaryWitnesses _)
      change accepts p x=true ↔ GuardedPrograms.valid (assertion p out _ narrow) x=true
      erw [assertion_value]
      simp [accepts,h,Output.value]

theorem output_width (p : Circuit) : ∀ row∈(output true p).clauses,row.length≤3 := by
  unfold output
  split
  · intro row member
    simp at member
    simp [member]
  · intro row member
    simp at member
  · intro row member
    change row∈(GuardedPrograms.rows _).map _ at member
    obtain ⟨raw,found,rfl⟩ := List.mem_map.mp member
    erw [List.length_map]
    apply GuardedPrograms.width _ 3 _ raw found
    exact ⟨(forOutput p _ true).bounded rfl,by simp⟩

def three : ParsimoniousReduction problem NumericRoutes.threeSatProblem where
  map p := ⟨output true p,output_width p⟩
  witnesses p := (reduction true).witnesses p

def sat : ParsimoniousReduction problem satProblem := reduction false

end NPFormal.CircuitSatCompiler
