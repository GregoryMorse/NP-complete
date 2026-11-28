import DeletionDirectedReach
import DeletionGateGrowth
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionDirectedShape
open DeletionLogic DeletionWarshall DeletionWarshallCircuit DeletionDirectedInit DeletionDirectedReach
open DeletionGateGrowth GadgetSubstitution

theorem cell_growth {m n : Nat} (s : State m) (r : Wires s n) (k i j : Fin n) :
    Growth s (cell s r k i j).state ∧ (cell s r k i j).state.N≤s.N+2 := by
  let meet := calculate s .conj (r i k) (r k j)
  let join := calculate meet.state .disj (meet.kept.wire (r i j)) meet.bit
  have a := calculate_growth s .conj (r i k) (r k j) (by decide)
  have b := calculate_growth meet.state .disj (meet.kept.wire (r i j)) meet.bit (by decide)
  change Growth s join.state ∧ join.state.N≤s.N+2
  have x : meet.state.N≤s.N+1 := a.2
  have y : join.state.N≤meet.state.N+1 := b.2
  exact ⟨DeletionGateGrowth.trans a.1 b.1,by omega⟩

theorem fill_growth {m n : Nat} (s : State m) (old out : Wires s n) (k : Fin n)
    (cs : List (Fin n × Fin n)) :
    Growth s (fillCircuit s old out k cs).state ∧ (fillCircuit s old out k cs).state.N≤s.N+2*cs.length := by
  induction cs generalizing s with
  | nil => simpa [fillCircuit] using (And.intro (same s) (Nat.le_refl s.N))
  | cons ij rest ih =>
    let r := cell s old k ij.1 ij.2
    let next := put (carry r.kept out) ij r.bit
    let tail := fillCircuit r.state (carry r.kept old) next k rest
    have a := cell_growth s old k ij.1 ij.2
    have b := ih r.state (carry r.kept old) next
    have x : r.state.N≤s.N+2 := a.2
    have y : tail.state.N≤r.state.N+2*rest.length := b.2
    rw [fillCircuit]
    change Growth s tail.state ∧ tail.state.N≤s.N+2*(ij::rest).length
    simp only [List.length_cons]
    exact ⟨DeletionGateGrowth.trans a.1 b.1,by omega⟩

theorem cells_length (n : Nat) : (cells n).length=n*n := by
  simp [cells,List.length_flatMap,Function.comp_def,List.map_const',List.sum_replicate_nat]

theorem phase_growth {m n : Nat} (s : State m) (old : Wires s n) (k : Fin n) :
    Growth s (phase s old k).state ∧ (phase s old k).state.N≤s.N+2*n*n := by
  have h := fill_growth s old old k (cells n)
  rw [cells_length,←Nat.mul_assoc] at h
  exact h

theorem close_growth {m n : Nat} (s : State m) (old : Wires s n) (ps : List (Fin n)) :
    Growth s (close s old ps).state ∧ (close s old ps).state.N≤s.N+ps.length*(2*n*n) := by
  induction ps generalizing s with
  | nil => simpa [close] using (And.intro (same s) (Nat.le_refl s.N))
  | cons p rest ih =>
    let a := phase s old p
    let tail := close a.state a.matrix rest
    have start := phase_growth s old p
    have later := ih a.state a.matrix
    let load := 2*n*n
    have x : a.state.N≤s.N+load := start.2
    have y : tail.state.N≤a.state.N+rest.length*load := later.2
    rw [close]
    change Growth s tail.state ∧ tail.state.N≤s.N+(rest.length+1)*load
    rw [Nat.succ_mul rest.length load]
    exact ⟨DeletionGateGrowth.trans start.1 later.1,by omega⟩

def activationCost {n : Nat} : Test n → Nat
  | .arc _ => 0
  | .vertices _ _ => 1

theorem activate_growth {m : Nat} (s : State m) (a : Test m) :
    Growth s (gate s a).state ∧ (gate s a).state.N≤s.N+activationCost a := by
  cases a with
  | arc _ => exact ⟨same s,Nat.le_refl _⟩
  | vertices u v => exact calculate_growth s .conj (input s u).neg (input s v).neg (by decide)

theorem init_growth {m n : Nat} (s : State m) (old : Wires s n) (js : List (Job n m)) :
    Growth s (initOn s old js).state ∧ (initOn s old js).state.N≤s.N+(js.map (fun j => activationCost j.check)).sum := by
  induction js generalizing s with
  | nil => exact ⟨same s,Nat.le_refl _⟩
  | cons h t ih =>
    let r := gate s h.check
    let tail := initOn r.state (put (carry r.kept old) h.edge r.bit) t
    have a := activate_growth s h.check
    have b := ih r.state (put (carry r.kept old) h.edge r.bit)
    have x : r.state.N≤s.N+activationCost h.check := a.2
    have y : tail.state.N≤r.state.N+(t.map (fun j => activationCost j.check)).sum := b.2
    rw [initOn]
    change Growth s tail.state ∧ tail.state.N≤s.N+((h::t).map (fun j => activationCost j.check)).sum
    simp only [List.map_cons,List.sum_cons]
    exact ⟨DeletionGateGrowth.trans a.1 b.1,by omega⟩

theorem mark_all {n m : Nat} (js : List (Job n m)) :
    mark (fun _ => true : Fin m → Bool) (fun _ _ => false : Matrix n Bool) js=(fun _ _ => false) := by
  induction js with
  | nil => rfl
  | cons h rest ih =>
    have bit : h.check.eval (fun _ => true)=false := by cases h.check <;> rfl
    have stays : put (fun _ _ => false) h.edge false=(fun _ _ => false) := by
      funext i j
      simp [put]
    rw [mark,bit,stays,ih]

theorem run_all {n : Nat} (ps : List (Fin n)) :
    run (fun _ _ => false : Matrix n Bool) ps=fun _ _ => false := by
  induction ps with
  | nil => rfl
  | cons p rest ih => exact ih

theorem normal_units {m n : Nat} (s : State m) (r : Wires s n)
    (killed : ∀ i,read s r (fun _ => true) i i=false) :
    let units := DeletionClauseLogic.normalize s.zero (diagonalRows s r)
    units.map List.length=List.replicate units.length 1 ∧ units.length≤n := by
  let d := diagonalRows s r
  let units := DeletionClauseLogic.normalize s.zero d
  change units.map List.length=List.replicate units.length 1 ∧ units.length≤n
  have one : ∀ row∈units,row.length=1 := by
    intro row present
    obtain ⟨raw,member,norm⟩ := List.mem_filterMap.mp present
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    have neq : (r i i).neg≠s.zero := by
      intro impossible
      have value : (r i i).eval (s.values (fun _ => true))=false := killed i
      have still := congrArg (fun l : Wire s.N => l.eval (s.values (fun _ => true))) impossible
      simp [value] at still
    by_cases skip : DeletionClauseLogic.tautology s.zero [(r i i).neg]=true
    · simp [DeletionClauseLogic.normalizeRow,skip] at norm
    · have count := congrArg (Option.map List.length) norm.symm
      simp [DeletionClauseLogic.normalizeRow,skip,DeletionClauseLogic.clean,neq] at count
      exact count
  have cap : units.length≤d.length := List.length_filterMap_le _ _
  exact ⟨(List.map_congr_left one).trans List.map_const',by simpa [d,diagonalRows] using cap⟩

def closed {m n : Nat} (s : State m) (js : List (Job n m)) :=
  let p := DeletionDirectedInit.build s js
  close p.state p.matrix (List.finRange n)

def unitCount {m n : Nat} (s : State m) (js : List (Job n m)) : Nat :=
  let r := closed s js
  (DeletionClauseLogic.normalize r.state.zero (diagonalRows r.state r.matrix)).length

theorem graph_tape {m n : Nat} (s : State m) (js : List (Job n m)) :
    let t := reach s js
    let g := t.N-s.N
    let d := unitCount s js
    lengths t=lengths s++triples g++List.replicate d 1 ∧
      g≤(js.map (fun j => activationCost j.check)).sum+2*n*n*n ∧ d≤n := by
  let p := DeletionDirectedInit.build s js
  let r := closed s js
  have start := init_growth s (blank s) js
  have finish := close_growth p.state p.matrix (List.finRange n)
  let info : Growth s r.state := DeletionGateGrowth.trans start.1 finish.1
  have dead : ∀ i,read r.state r.matrix (fun _ => true) i i=false := by
    intro i
    change read (close p.state p.matrix (List.finRange n)).state
      (close p.state p.matrix (List.finRange n)).matrix (fun _ => true) i i=false
    rw [(close p.state p.matrix _).values,p.values,mark_all,run_all]
  have units := normal_units r.state r.matrix dead
  change lengths (preventCycles r.state r.matrix)=
      lengths s++triples (r.state.N-s.N)++List.replicate (unitCount s js) 1 ∧ _ ∧ _
  refine ⟨?_,?_,units.2⟩
  · change (GuardedPrograms.rows r.state.script ++
        DeletionClauseLogic.normalize r.state.zero (diagonalRows r.state r.matrix)).map List.length=_
    rw [List.map_append]
    change lengths r.state ++ _ = _
    rw [info.tape,units.1]
    rfl
  · have hi : p.state.N≤s.N+(js.map (fun j => activationCost j.check)).sum := start.2
    have hc : r.state.N≤p.state.N+(List.finRange n).length*(2*n*n) := finish.2
    rw [List.length_finRange,Nat.mul_comm n (2*n*n)] at hc
    change r.state.N-s.N≤_
    omega

theorem width_append (a b : List Nat) :
    (a++b).foldr max 0=max (a.foldr max 0) (b.foldr max 0) := by
  induction a with
  | nil => simp
  | cons x rest ih => simp [ih]

theorem width_gates (n : Nat) : (triples n).foldr max 0=if n=0 then 0 else 3 := by
  induction n with
  | zero => rfl
  | succ k ih => by_cases empty : k=0 <;> simp [triples,ih,empty]

theorem width_units (n : Nat) : (List.replicate n 1).foldr max 0=if n=0 then 0 else 1 := by
  induction n with
  | zero => rfl
  | succ k ih => by_cases empty : k=0 <;> simp [List.replicate_succ,ih,empty]

theorem output_lengths {m : Nat} (s : State m) :
    (GuardedPrograms.output s.script).clauses.map List.length=lengths s := by
  simp [GuardedPrograms.output,FiniteCNF.formula,lengths,List.map_map,Function.comp_def]

theorem parameters {m n : Nat} (s : State m) (js : List (Job n m)) :
    let t := reach s js
    let f := GuardedPrograms.output s.script
    let result := GuardedPrograms.output t.script
    let g := t.N-s.N
    let d := unitCount s js
    result.n=f.n+g ∧ result.clauses.length=f.clauses.length+3*g+d ∧
      (result.clauses.map List.length).sum=(f.clauses.map List.length).sum+7*g+d ∧
      TightCoverCNF.width result = max (max (TightCoverCNF.width f) (if g=0 then 0 else 3))
        (if d=0 then 0 else 1) := by
  let t := reach s js
  let p := DeletionDirectedInit.build s js
  let r := closed s js
  let g := t.N-s.N
  let d := unitCount s js
  let f := GuardedPrograms.output s.script
  let result := GuardedPrograms.output t.script
  have tape : result.clauses.map List.length=f.clauses.map List.length++triples g++List.replicate d 1 := by
    rw [output_lengths,output_lengths]
    exact (graph_tape s js).1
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

theorem vertex_gate_bound {n : Nat} (arcs : TightCoverBudget.Edges n) (s : State n) :
    (reach s (vertexJobs arcs)).N-s.N≤arcs.length+2*n*n*n := by
  have law := (graph_tape s (vertexJobs arcs)).2.1
  simpa [vertexJobs,activationCost,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat] using law

theorem arc_gate_bound {n : Nat} (arcs : TightCoverBudget.Edges n) (s : State arcs.length) :
    (reach s (arcJobs arcs)).N-s.N≤2*n*n*n := by
  have law := (graph_tape s (arcJobs arcs)).2.1
  simpa [arcJobs,activationCost,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat] using law

theorem width_preserved {m n : Nat} (s : State m) (js : List (Job n m))
    (budget : TightCoverCNF.width (GuardedPrograms.output s.script)≤3) :
    TightCoverCNF.width (GuardedPrograms.output (reach s js).script)≤3 := by
  rw [(parameters s js).2.2.2]
  by_cases g : (reach s js).N-s.N=0 <;> by_cases d : unitCount s js=0 <;> simp [g,d,budget] <;> omega

end NPFormal.DeletionDirectedShape
