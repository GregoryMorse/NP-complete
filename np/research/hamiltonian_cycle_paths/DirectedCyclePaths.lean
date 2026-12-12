import LastPermutation
import NPFormal.DirectedSplit
import NPFormal.Hamiltonian.PathCycleSemantics

namespace NPFormal.DirectedCyclePaths

open PermutationMatrix HamiltonianMatrix TraversalSymmetry

def adjacent {n : Nat} (large : 2 ≤ n) (source : Fin n → Fin n → Bool) :
    Fin (n+1) → Fin (n+1) → Bool :=
  Fin.lastCases (fun _ => false) fun u =>
    Fin.lastCases (source u (zero n large)) fun v =>
      if v = zero n large then false else source u v

theorem from_terminal {n : Nat} (large : 2 ≤ n) (source : Fin n → Fin n → Bool) (v : Fin (n+1)) :
    adjacent large source (Fin.last n) v = false := by simp [adjacent]

theorem into_start {n : Nat} (large : 2 ≤ n) (source : Fin n → Fin n → Bool) (u : Fin (n+1)) :
    adjacent large source u (zero n large).castSucc = false := by
  refine Fin.lastCases ?_ (fun u' => ?_) u <;> simp [adjacent]

theorem into_terminal {n : Nat} (large : 2 ≤ n) (source : Fin n → Fin n → Bool) (u : Fin n) :
    adjacent large source u.castSucc (Fin.last n) = source u (zero n large) := by
  simp [adjacent]

theorem interior_arc {n : Nat} (large : 2 ≤ n) (source : Fin n → Fin n → Bool) (u v : Fin n)
    (away : v ≠ zero n large) :
    adjacent large source u.castSucc v.castSucc = source u v := by simp [adjacent, away]

private theorem step_at {n : Nat} (large : 2 ≤ n) (source : Fin n → Fin n → Bool)
    (p : Permutation n) (rooted : Rooted large p.val) (i : Fin n) :
    adjacent large source (((LastPermutation.witnesses n).encode p).val.val i.castSucc)
      (((LastPermutation.witnesses n).encode p).val.val i.succ) =
      source (p.val i) (p.val (next i)) := by
  by_cases before : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,before⟩
    have position : i.succ = j.castSucc := Fin.ext rfl
    have advance : next i = j := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt before
    have away : p.val j ≠ zero n large := by
      intro atRoot
      have same := p.property.1 _ _ (atRoot.trans rooted.symm)
      have labels := congrArg Fin.val same
      change i.val+1 = 0 at labels
      omega
    rw [position, LastPermutation.encode_cast, LastPermutation.encode_cast,
      interior_arc large source _ _ away, advance]
  · have final : i.val+1 = n := by have bound := i.isLt; omega
    have position : i.succ = Fin.last n := Fin.ext final
    have advance : next i = zero n large := by
      apply Fin.ext
      change (i.val+1)%n = 0
      rw [final, Nat.mod_self]
    rw [position, ((LastPermutation.witnesses n).encode p).property,
      LastPermutation.encode_cast, into_terminal, advance, rooted]

theorem steps_append {n : Nat} (large : 2 ≤ n) (source : Fin n → Fin n → Bool)
    (p : Permutation n) (rooted : Rooted large p.val) :
    PathCycleSemantics.steps (adjacent large source) ((LastPermutation.witnesses n).encode p).val ↔
      Traversal source p.val := by
  constructor
  · intro walk i
    exact (step_at large source p rooted i).symm.trans (walk i.castSucc i.succ rfl)
  · intro cycle u v successor
    let i : Fin n := ⟨u.val,by have bound := v.isLt; omega⟩
    have left : i.castSucc = u := Fin.ext rfl
    have right : i.succ = v := Fin.ext successor.symm
    rw [← left, ← right, step_at large source p rooted]
    exact cycle i

theorem forced_endpoints {n : Nat} (large : 2 ≤ n) (source : Fin n → Fin n → Bool)
    (p : Permutation (n+1)) (valid : PathCycleSemantics.steps (adjacent large source) p) :
    p.val (zero n large).castSucc = (zero n large).castSucc ∧
      p.val (Fin.last n) = Fin.last n := by
  obtain ⟨start, atStart⟩ := p.property.2 (zero n large).castSucc
  obtain ⟨finish, atFinish⟩ := p.property.2 (Fin.last n)
  constructor
  · have atFirst : start = (zero n large).castSucc := by
      apply Fin.ext
      change start.val=0
      by_cases first : start.val=0
      · exact first
      · let earlier : Fin (n+1) := ⟨start.val-1, by have bound := start.isLt; omega⟩
        have edge := valid earlier start (by change start.val=start.val-1+1; omega)
        rw [atStart, into_start] at edge
        contradiction
    exact (congrArg p.val atFirst).symm.trans atStart
  · have atLast : finish = Fin.last n := by
      apply Fin.ext
      change finish.val=n
      by_cases last : finish.val=n
      · exact last
      · let later : Fin (n+1) := ⟨finish.val+1, by have bound := finish.isLt; omega⟩
        have edge := valid finish later rfl
        rw [atFinish, from_terminal] at edge
        contradiction
    exact (congrArg p.val atLast).symm.trans atFinish

abbrev PositivePaths {n : Nat} (large : 2 ≤ n) (source : Fin n → Fin n → Bool) :=
  {p : Permutation (n+1) // PathCycleSemantics.steps (adjacent large source) p}

private def pathEnd {n : Nat} (large : 2 ≤ n) (source : Fin n → Fin n → Bool)
    (path : PositivePaths large source) : LastPermutation.FixedLast n :=
  ⟨path.val,(forced_endpoints large source path.val path.property).2⟩

private def closePath {n : Nat} (large : 2 ≤ n) (source : Fin n → Fin n → Bool)
    (path : PositivePaths large source) : RootedCycles large source := by
  let endOfPath := pathEnd large source path
  let p := (LastPermutation.witnesses n).decode endOfPath
  have root : Rooted large p.val := by
    have start := LastPermutation.decode_cast endOfPath (zero n large)
    have forced := (forced_endpoints large source path.val path.property).1
    have labels := congrArg (fun x : Fin (n+1) => x.val) (start.trans forced)
    exact Fin.ext labels
  refine ⟨p,root,(steps_append large source p root).mp ?_⟩
  rw [(LastPermutation.witnesses n).encode_decode endOfPath]
  exact path.property

def positiveWitnesses {n : Nat} (large : 2 ≤ n) (source : Fin n → Fin n → Bool) :
    WitnessEquiv (RootedCycles large source) (PositivePaths large source) where
  encode p := ⟨((LastPermutation.witnesses n).encode p.val).val,
    (steps_append large source p.val p.property.1).mpr p.property.2⟩
  decode := closePath large source
  decode_encode p := Subtype.ext ((LastPermutation.witnesses n).decode_encode p.val)
  encode_decode p := Subtype.ext
    (congrArg (fun w : LastPermutation.FixedLast n => w.val)
      ((LastPermutation.witnesses n).encode_decode (pathEnd large source p)))

def emptyGraph : HamiltonianEncoding.Instance := ⟨2,true,fun _ _ => false⟩

def graph (source : DirectedSplit.Instance) : HamiltonianEncoding.Instance :=
  if live : 2 ≤ source.n then ⟨source.n+1,true,adjacent live source.adjacent⟩ else emptyGraph

theorem empty_path (p : Solutions PathCycleSemantics.problem emptyGraph) : False := by
  have step := p.property.1 (0 : Fin 2) (1 : Fin 2) (by decide)
  exact Bool.noConfusion step

def pathWitnesses (source : DirectedSplit.Instance) :
    WitnessEquiv (Solutions DirectedSplit.problem source)
      (Solutions PathCycleSemantics.problem (graph source)) := by
  by_cases live : 2 ≤ source.n
  · simp only [graph, dite_eq_left live]
    let plain : WitnessEquiv (PositivePaths live source.adjacent)
        (Solutions PathCycleSemantics.problem ⟨source.n+1,true,adjacent live source.adjacent⟩) :=
      { encode := fun w => ⟨w.val,w.property,fun bad => Bool.noConfusion bad⟩
        decode := fun w => ⟨w.val,w.property.1⟩
        decode_encode := fun _ => rfl
        encode_decode := fun _ => rfl }
    exact ((DirectedSplit.sourceWitnesses source live).trans (positiveWitnesses live source.adjacent)).trans plain
  · simp only [graph,dite_eq_right live]
    have empty := HamiltonianEncoding.small_source (DirectedSplit.sourceGraph source) live
    exact ⟨fun p => (empty p).elim, fun p => (empty_path p).elim,
      fun p => (empty p).elim, fun p => (empty_path p).elim⟩

def reduction : ParsimoniousReduction DirectedSplit.problem PathCycleSemantics.problem where
  map := graph
  witnesses := pathWitnesses

def outputOrder (source : DirectedSplit.Instance) : Nat := if 2 ≤ source.n then source.n+1 else 2

theorem graph_order (source : DirectedSplit.Instance) : (graph source).n = outputOrder source := by
  by_cases live : 2 ≤ source.n <;> simp [graph, outputOrder, live, emptyGraph]

theorem graph_directed (source : DirectedSplit.Instance) : (graph source).directed = true := by
  by_cases live : 2 ≤ source.n <;> simp [graph, live, emptyGraph]

end NPFormal.DirectedCyclePaths
