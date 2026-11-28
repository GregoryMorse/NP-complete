import DeletionForestReach
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionForestShape
open TightCoverBudget DeletionLogic DeletionWarshallCircuit DeletionForestCircuit
open DeletionSymmetricClosure (Symmetric upperCells)
open DeletionGateGrowth
open DeletionDirectedShape (output_lengths width_append width_gates)

theorem crossing_growth {n : Nat} (s : State n) (r : Wires s n) (e : Fin n × Fin n) (a b : Fin n) :
    Growth s (crossing s r e a b).state ∧ (crossing s r e a b).state.N≤s.N+3 := by
  let p := calculate s .conj (r a e.1) (r e.2 b)
  let q := calculate p.state .conj (p.kept.wire (r a e.2)) (p.kept.wire (r e.1 b))
  let t := calculate q.state .disj (q.kept.wire p.bit) q.bit
  have first : Growth s p.state ∧ p.state.N≤s.N+1 := calculate_growth s .conj _ _ (by decide)
  have second : Growth p.state q.state ∧ q.state.N≤p.state.N+1 := calculate_growth p.state .conj _ _ (by decide)
  have third : Growth q.state t.state ∧ t.state.N≤q.state.N+1 := calculate_growth q.state .disj _ _ (by decide)
  change Growth s t.state ∧ t.state.N≤s.N+3
  exact ⟨DeletionGateGrowth.trans (DeletionGateGrowth.trans first.1 second.1) third.1,by omega⟩

theorem cell_growth {n : Nat} (s : State n) (r : Wires s n) (active : Wire s.N)
    (e : Fin n × Fin n) (a b : Fin n) :
    Growth s (updateCell s r active e a b).state ∧ (updateCell s r active e a b).state.N≤s.N+5 := by
  let p := crossing s r e a b
  let q := calculate p.state .conj (p.kept.wire active) p.bit
  let t := calculate q.state .disj ((p.kept.trans q.kept).wire (r a b)) q.bit
  have first : Growth s p.state ∧ p.state.N≤s.N+3 := crossing_growth s r e a b
  have second : Growth p.state q.state ∧ q.state.N≤p.state.N+1 := calculate_growth p.state .conj _ _ (by decide)
  have third : Growth q.state t.state ∧ t.state.N≤q.state.N+1 := calculate_growth q.state .disj _ _ (by decide)
  change Growth s t.state ∧ t.state.N≤s.N+5
  exact ⟨DeletionGateGrowth.trans (DeletionGateGrowth.trans first.1 second.1) third.1,by omega⟩

theorem fill_growth {n : Nat} (s : State n) (r out : Wires s n) (active : Wire s.N)
    (e : Fin n × Fin n) (cs : List (Fin n × Fin n)) :
    Growth s (fillUpdate s r out active e cs).state ∧ (fillUpdate s r out active e cs).state.N≤s.N+5*cs.length := by
  induction cs generalizing s with
  | nil => exact ⟨same s,by simp [fillUpdate]⟩
  | cons a rest ih =>
    let p := updateCell s r active e a.1 a.2
    let q := fillUpdate p.state (carry p.kept r) (put (carry p.kept out) a p.bit) (p.kept.wire active) e rest
    have first : Growth s p.state ∧ p.state.N≤s.N+5 := cell_growth s r active e a.1 a.2
    have later : Growth p.state q.state ∧ q.state.N≤p.state.N+5*rest.length :=
      ih p.state (carry p.kept r) (put (carry p.kept out) a p.bit) (p.kept.wire active)
    rw [fillUpdate]
    change Growth s q.state ∧ q.state.N≤s.N+5*(a::rest).length
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    exact ⟨DeletionGateGrowth.trans first.1 later.1,by omega⟩

theorem block_tape {n : Nat} (s : State n) (r : Wires s n) (active : Wire s.N)
    (e : Fin n × Fin n) :
    lengths (block s r active e)=lengths s++(DeletionForestCircuit.guardRows s r active e).map List.length := by
  change (GuardedPrograms.rows s.script ++ DeletionForestCircuit.guardRows s r active e).map List.length=_
  exact List.map_append

theorem guard_sizes {n : Nat} (s : State n) (r : Wires s n) (active : Wire s.N) (e : Fin n × Fin n)
    (quiet : active.eval (s.values (fun _ => true))=false) :
    let widths := (DeletionForestCircuit.guardRows s r active e).map List.length
    widths=[] ∨ widths=[1] ∨ widths=[2] := by
  have notTrue : active≠s.zero.neg := by
    intro same
    have equal := congrArg (fun l : Wire s.N => l.eval (s.values (fun _ => true))) same
    simp [quiet] at equal
  dsimp only [DeletionForestCircuit.guardRows,DeletionLogic.guardRows]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

def edgeTape {n : Nat} (s : State n) (r : Wires s n) (e : Fin n × Fin n) : List Nat :=
  let p := DeletionDirectedInit.gate s (use e)
  (DeletionForestCircuit.guardRows p.state (carry p.kept r) p.bit e).map List.length

theorem edge_tape {n : Nat} (s : State n) (r : Wires s n) (e : Fin n × Fin n)
    (symm : ∀ w,Symmetric (read s r w)) :
    let p := DeletionDirectedInit.gate s (use e)
    let t := (DeletionForestCircuit.insert s r e symm).state
    lengths t=lengths s++triples (p.state.N-s.N)++edgeTape s r e++triples (t.N-p.state.N) ∧
      s.N≤p.state.N ∧ p.state.N≤t.N ∧ t.N≤s.N+(1+5*(upperCells n).length) := by
  let p := DeletionDirectedInit.gate s (use e)
  let old := carry p.kept r
  let q := block p.state old p.bit e
  let kept := block_keeps p.state old p.bit e
  let t := (DeletionForestCircuit.insert s r e symm).state
  have activate : Growth s p.state ∧ p.state.N≤s.N+1 :=
    DeletionDirectedShape.activate_growth s (use e)
  have phase : Growth q t ∧ t.N≤q.N+5*(upperCells n).length :=
    fill_growth q (carry kept old) (carry kept old) (kept.wire p.bit) e (upperCells n)
  have sameDim : q.N=p.state.N := rfl
  change lengths t=lengths s++triples (p.state.N-s.N)++edgeTape s r e++triples (t.N-p.state.N) ∧ _
  refine ⟨?_,activate.1.dimension,by simpa only [sameDim] using phase.1.dimension,?_⟩
  · rw [phase.1.tape,block_tape,activate.1.tape,sameDim]
    rfl
  · have first : p.state.N≤s.N+1 := activate.2
    have last : t.N≤q.N+5*(upperCells n).length := phase.2
    change t.N≤_
    omega

def guards {n : Nat} (s : State n) (r : Wires s n) (symm : ∀ w,Symmetric (read s r w)) :
    Edges n → List Nat
  | [] => []
  | e::rest =>
    let t := DeletionForestCircuit.insert s r e symm
    edgeTape s r e ++ guards t.state t.matrix (after_symmetric s r e symm) rest

theorem guards_bounds {n : Nat} (s : State n) (r : Wires s n)
    (symm : ∀ w,Symmetric (read s r w)) (es : Edges n) :
    (guards s r symm es).length≤es.length ∧ ∀ d∈guards s r symm es,d=1 ∨ d=2 := by
  induction es generalizing s with
  | nil => simp [guards]
  | cons e rest ih =>
    let p := DeletionDirectedInit.gate s (use e)
    let t := DeletionForestCircuit.insert s r e symm
    let more := guards t.state t.matrix (after_symmetric s r e symm) rest
    have quiet : p.bit.eval (p.state.values (fun _ => true))=false :=
      (p.bit_correct (fun _ => true)).trans rfl
    have shape : edgeTape s r e=[] ∨ edgeTape s r e=[1] ∨ edgeTape s r e=[2] :=
      guard_sizes p.state (carry p.kept r) p.bit e quiet
    have next : more.length≤rest.length ∧ ∀ d∈more,d=1 ∨ d=2 :=
      ih t.state t.matrix (after_symmetric s r e symm)
    rw [guards]
    change (edgeTape s r e ++ more).length≤(e::rest).length ∧ ∀ d∈edgeTape s r e ++ more,d=1 ∨ d=2
    rcases shape with skipped | unit | pair
    · rw [skipped,List.nil_append,List.length_cons]
      exact ⟨Nat.le_succ_of_le next.1,next.2⟩
    · rw [unit]
      simp only [List.cons_append,List.nil_append,List.length_cons,Nat.succ_le_succ_iff,List.mem_cons]
      exact ⟨next.1,fun d h => h.elim Or.inl (next.2 d)⟩
    · rw [pair]
      simp only [List.cons_append,List.nil_append,List.length_cons,Nat.succ_le_succ_iff,List.mem_cons]
      exact ⟨next.1,fun d h => h.elim Or.inr (next.2 d)⟩

theorem tape_permuted {n : Nat} (s : State n) (r : Wires s n)
    (symm : ∀ w,Symmetric (read s r w)) (es : Edges n) :
    let t := finish s r symm es
    (lengths t).Perm (lengths s++triples (t.N-s.N)++guards s r symm es) ∧
      s.N≤t.N ∧ t.N≤s.N+es.length*(1+5*(upperCells n).length) := by
  induction es generalizing s with
  | nil => exact ⟨by simp [finish,guards,triples],Nat.le_refl _,by simp [finish]⟩
  | cons e rest ih =>
    let p := DeletionDirectedInit.gate s (use e)
    let v := DeletionForestCircuit.insert s r e symm
    let t := finish v.state v.matrix (after_symmetric s r e symm) rest
    let g := p.state.N-s.N
    let h := v.state.N-p.state.N
    let j := t.N-v.state.N
    let extra := guards v.state v.matrix (after_symmetric s r e symm) rest
    have step : lengths v.state=lengths s++triples g++edgeTape s r e++triples h ∧
        s.N≤p.state.N ∧ p.state.N≤v.state.N ∧
        v.state.N≤s.N+(1+5*(upperCells n).length) := edge_tape s r e symm
    have tail : (lengths t).Perm (lengths v.state++triples j++extra) ∧
        v.state.N≤t.N ∧ t.N≤v.state.N+rest.length*(1+5*(upperCells n).length) :=
      ih v.state v.matrix (after_symmetric s r e symm)
    change (lengths t).Perm (lengths s++triples (t.N-s.N)++(edgeTape s r e++extra)) ∧
      s.N≤t.N ∧ t.N≤s.N+(e::rest).length*(1+5*(upperCells n).length)
    refine ⟨?_,by omega,?_⟩
    · have identity : t.N-s.N=g+(h+j) := by dsimp only [g,h,j]; omega
      rw [identity,triples_add,triples_add (a:=h)]
      have reorder := List.Perm.append_left (lengths s++triples g)
        (List.perm_append_comm (l₁:=edgeTape s r e) (l₂:=triples h++triples j))
      have ordered := reorder.append_right extra
      rw [step.1] at tail
      exact tail.1.trans (by simpa only [List.append_assoc] using ordered)
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

theorem width_perm {a b : List Nat} (p : a.Perm b) : a.foldr max 0=b.foldr max 0 := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y rest => simp [Nat.max_left_comm]
  | trans _ _ ab bc => exact ab.trans bc

theorem parameters {n : Nat} (s : State n) (es : Edges n) :
    let t := reach s es
    let f := GuardedPrograms.output s.script
    let out := GuardedPrograms.output t.script
    let g := t.N-s.N
    let ds := guards s (empty s) (empty_symmetric s) es
    out.n=f.n+g ∧ out.clauses.length=f.clauses.length+3*g+ds.length ∧
      (out.clauses.map List.length).sum=(f.clauses.map List.length).sum+7*g+ds.sum ∧
      TightCoverCNF.width out=max (max (TightCoverCNF.width f) (if g=0 then 0 else 3)) (ds.foldr max 0) := by
  let t := reach s es
  let f := GuardedPrograms.output s.script
  let out := GuardedPrograms.output t.script
  let g := t.N-s.N
  let ds := guards s (empty s) (empty_symmetric s) es
  have p := tape_permuted s (empty s) (empty_symmetric s) es
  have rows : (out.clauses.map List.length).Perm (f.clauses.map List.length++triples g++ds) := by
    rw [output_lengths,output_lengths]
    exact p.1
  have le : s.N≤t.N := p.2.1
  refine ⟨?_,?_,?_,?_⟩
  · change t.N=s.N+(t.N-s.N)
    omega
  · simpa only [List.length_map,List.length_append,(triple_sizes g).1] using rows.length_eq
  · simpa only [List.sum_append,(triple_sizes g).2] using rows.sum_nat
  · unfold TightCoverCNF.width
    rw [width_perm rows,width_append,width_append,width_gates]

theorem gate_bound {n : Nat} (s : State n) (es : Edges n) :
    (reach s es).N-s.N≤es.length*(1+5*(upperCells n).length) := by
  have bound : (reach s es).N≤s.N+es.length*(1+5*(upperCells n).length) :=
    (tape_permuted s (empty s) (empty_symmetric s) es).2.2
  omega

theorem width_preserved {n : Nat} (s : State n) (es : Edges n)
    (budget : TightCoverCNF.width (GuardedPrograms.output s.script)≤3) :
    TightCoverCNF.width (GuardedPrograms.output (reach s es).script)≤3 := by
  have width (rows : List Nat) (small : ∀ x∈rows,x=1 ∨ x=2) : rows.foldr max 0≤3 := by
    induction rows with
    | nil => decide
    | cons a rest ih =>
      have head := small a List.mem_cons_self
      have tail := ih (fun x h => small x (List.mem_cons_of_mem a h))
      simp only [List.foldr_cons,Nat.max_le]
      exact ⟨head.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide),tail⟩
  have guard := width _ (guards_bounds s (empty s) (empty_symmetric s) es).2
  rw [(parameters s es).2.2.2]
  by_cases g : (reach s es).N-s.N=0 <;> simp [g,budget,guard,Nat.max_le]

end NPFormal.DeletionForestShape
