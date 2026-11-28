import DeletionParityReach
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionParityShape
open TightCoverBudget DeletionLogic DeletionWarshall DeletionWarshallCircuit
open DeletionGateGrowth DeletionParityWalk DeletionParityReach
open DeletionParityGraph (initOn start use)
open DeletionDirectedShape (normal_units output_lengths width_append width_gates width_units)

theorem init_growth {n : Nat} (s : State n) (previous : Wires s (2*n)) (es : Edges n) :
    Growth s (initOn s previous es).state ∧ (initOn s previous es).state.N≤s.N+es.length := by
  induction es generalizing s with
  | nil => exact ⟨same s,by simp [initOn]⟩
  | cons e rest ih =>
    let r := DeletionDirectedInit.gate s (use e)
    let updated := DeletionParityGraph.write (carry r.kept previous) e r.bit
    let tail := initOn r.state updated rest
    have first : Growth s r.state ∧ r.state.N≤s.N+1 :=
      DeletionDirectedShape.activate_growth s (use e)
    have next : Growth r.state tail.state ∧ tail.state.N≤r.state.N+rest.length :=
      ih r.state updated
    rw [initOn]
    change Growth s tail.state ∧ tail.state.N≤s.N+(e::rest).length
    simp only [List.length_cons]
    exact ⟨DeletionGateGrowth.trans first.1 next.1,by omega⟩

def closed {n : Nat} (s : State n) (es : Edges n) :=
  let p := start s es
  DeletionSymmetricClosure.close p.state p.matrix (DeletionParityGraph.initial_symmetry s es)
    (List.finRange (2*n))

def unitCount {n : Nat} (s : State n) (es : Edges n) : Nat :=
  let r := closed s es
  (DeletionClauseLogic.normalize r.state.zero (diagonalRows r.state (paired r.matrix))).length

theorem all_deleted {n : Nat} (s : State n) (es : Edges n) (i : Fin n) :
    read (closed s es).state (paired (closed s es).matrix) (fun _ => true) i i=false := by
  let p := start s es
  change read (closed s es).state (closed s es).matrix (fun _ => true) (port i false) (port i true)=false
  rw [(closed s es).values,p.values]
  cases h : run (DeletionParityGraph.mark (fun _ => true) (DeletionParityGraph.identity n) es)
      (List.finRange (2*n)) (port i false) (port i true)
  · rfl
  · rcases (DeletionParityGraph.reachable es (fun _ => true) _ _).mp h with eq | path
    · have impossible := congrArg parity eq
      simp at impossible
    · have reject {a b : Fin (2*n)} (walk : Path (DeletionParityGraph.Live es (fun _ => true)) a b) :
          False := by
        induction walk with
        | step arc _ _ =>
          have impossible : true=false := arc.1.2.1
          cases impossible
        | append _ _ ih _ => exact ih
      exact (reject path).elim

theorem graph_tape {n : Nat} (s : State n) (es : Edges n) :
    let t := reach s es
    let g := t.N-s.N
    let d := unitCount s es
    lengths t=lengths s++triples g++List.replicate d 1 ∧
      g≤es.length+(2*n)*((2*n)*(2*n-1)) ∧ d≤n := by
  let p := start s es
  let r := closed s es
  have first : Growth s p.state ∧ p.state.N≤s.N+es.length :=
    init_growth s (DeletionParityGraph.startWires s) es
  have rest : Growth p.state r.state ∧
      r.state.N≤p.state.N+(List.finRange (2*n)).length*(2*(DeletionSymmetricClosure.upperCells (2*n)).length) :=
    DeletionSymmetricClosure.close_growth p.state p.matrix (DeletionParityGraph.initial_symmetry s es) _
  have growth := DeletionGateGrowth.trans first.1 rest.1
  have units := normal_units r.state (paired r.matrix) (all_deleted s es)
  change lengths (preventCycles r.state (paired r.matrix))=
      lengths s++triples (r.state.N-s.N)++List.replicate (unitCount s es) 1 ∧ _ ∧ _
  refine ⟨?_,?_,units.2⟩
  · change (GuardedPrograms.rows r.state.script ++
        DeletionClauseLogic.normalize r.state.zero (diagonalRows r.state (paired r.matrix))).map List.length=_
    rw [List.map_append]
    change lengths r.state ++ _ = _
    rw [growth.tape,units.1]
    rfl
  · have startBound : p.state.N≤s.N+es.length := first.2
    have phaseBound := rest.2
    rw [List.length_finRange,DeletionSymmetricClosure.upper_count] at phaseBound
    change r.state.N-s.N≤_
    omega

theorem parameters {n : Nat} (s : State n) (es : Edges n) :
    let t := reach s es
    let f := GuardedPrograms.output s.script
    let result := GuardedPrograms.output t.script
    let g := t.N-s.N
    let d := unitCount s es
    result.n=f.n+g ∧ result.clauses.length=f.clauses.length+3*g+d ∧
      (result.clauses.map List.length).sum=(f.clauses.map List.length).sum+7*g+d ∧
      TightCoverCNF.width result = max (max (TightCoverCNF.width f) (if g=0 then 0 else 3))
        (if d=0 then 0 else 1) := by
  let t := reach s es
  let p := start s es
  let r := closed s es
  let g := t.N-s.N
  let d := unitCount s es
  let f := GuardedPrograms.output s.script
  let result := GuardedPrograms.output t.script
  have tape : result.clauses.map List.length=f.clauses.map List.length++triples g++List.replicate d 1 := by
    rw [output_lengths,output_lengths]
    exact (graph_tape s es).1
  have bound : s.N≤t.N :=
    Nat.le_trans p.keeps.grows r.keeps.grows
  change result.n=f.n+g ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · change t.N=s.N+(t.N-s.N)
    omega
  · simpa only [List.length_map,List.length_append,List.length_replicate,(triple_sizes g).1] using
      congrArg List.length tape
  · rw [tape,List.sum_append,List.sum_append,(triple_sizes g).2,List.sum_replicate_nat,Nat.mul_one]
  · unfold TightCoverCNF.width
    rw [tape,width_append,width_append,width_gates,width_units]

theorem width_preserved {n : Nat} (s : State n) (es : Edges n)
    (budget : TightCoverCNF.width (GuardedPrograms.output s.script)≤3) :
    TightCoverCNF.width (GuardedPrograms.output (reach s es).script)≤3 := by
  rw [(parameters s es).2.2.2]
  by_cases g : (reach s es).N-s.N=0 <;> by_cases d : unitCount s es=0 <;> simp [g,d,budget] <;> omega

end NPFormal.DeletionParityShape
