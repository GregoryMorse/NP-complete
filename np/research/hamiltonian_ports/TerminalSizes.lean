import TerminalPort
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TerminalPort
open TypedGraphRoutes SatCycleSuffixes SatCycleSuffixSizes
open PortGraph PortNumbering PortGraphs SatPortSizes

/-- Count actual off-diagonal arcs, independently of the emitted tape length. -/
theorem counted {ws : List Nat} {m : Nat} (live : ws≠[])
    (t : Tape (Width ws) m) (mandatory : Bool) :
    (HamiltonianBounds.arcs (sparseAdjacent live t mandatory)).length =
      (emitNumbered live t mandatory).length ∧
    ∀ u, sparseAdjacent live t mandatory u u=false := by
  have loopless (u : Fin (Order ws m)) : sparseAdjacent live t mandatory u u=false := by
    rw [sparse_correct]
    apply Bool.eq_false_iff.mpr
    intro loop
    have self := of_decide_eq_true loop
    cases h : (labelsEquiv ws m live).decode u with
    | spine i =>
      rw [h] at self
      change i=Fin.last ws.length ∧ i=0 at self
      have huge := List.length_pos_iff.mpr live
      have a := congrArg Fin.val self.1
      have b := congrArg Fin.val self.2
      simp only [Fin.val_last,Fin.val_zero] at a b
      omega
    | row j a =>
      rw [h] at self
      change j=j ∧ line mandatory (t.positive j) a.val a.val at self
      rcases self.2.1 with h | h <;> omega
    | clause _ => rw [h] at self; exact self
  refine ⟨?_,loopless⟩
  have same : sparseAdjacent live t mandatory = SplitArcTape.edgeAdj (emitNumbered live t mandatory) := by
    funext u v
    apply Bool.eq_iff_iff.mpr
    rw [sparseAdjacent,List.contains_iff_mem]
    exact ⟨decide_eq_true,of_decide_eq_true⟩
  rw [same]
  refine SplitArcCardinality.tape_length _ (emitNumbered_nodup live t mandatory) ?_
  rintro ⟨u,v⟩ found equal
  change u=v at equal
  subst v
  exact Bool.noConfusion ((loopless u).symm.trans (List.contains_iff_mem.mpr found))

abbrev Size := Nat × Nat

def core (plan : Plan) (f : CNF) : Size :=
  match plan with
  | .optional => (3*f.n+3*literals f+f.clauses.length+1, 6*f.n+8*literals f+1)
  | .terminal => (3*vars f+10*triples f+1, 6*vars f+21*triples f+1)
  | .pinned => (3*f.n+10*f.clauses.length+16*pins f+42*gates f+1,
                 6*f.n+21*f.clauses.length+33*pins f+87*gates f+1)

def size (plan : Plan) (f : CNF) : Size :=
  if ExactOneEmission.bad f then (0,0) else if f.n=0 then (2,2) else core plan f

def undirectedSize (plan : Plan) (f : CNF) : Size :=
  if ExactOneEmission.bad f then (0,0) else if f.n=0 then (3,3) else
    (3*(core plan f).1, 2*(core plan f).1+(core plan f).2)

def countedGraph (g : (cycleProblem true).Instance) (s : Size) : Prop :=
  g.val.n=s.1 ∧ (HamiltonianBounds.arcs g.val.adjacent).length=s.2 ∧ ∀ u, g.val.adjacent u u=false

theorem raw (f : CNF) (live : 0<f.n) (mandatory : Bool) :
    countedGraph (PortGraphs.graph true f (WitnessEquiv.refl _) mandatory live)
      (3*f.n+3*literals f+f.clauses.length+1,6*f.n+(if mandatory then 7 else 8)*literals f+1) := by
  let order : PortTape.RowOrder f := WitnessEquiv.refl _
  have actual := counted (liveWidths f order live) (PortTape.tape f order) mandatory
  have spec := raw_sizes f order live mandatory
  exact ⟨spec.1,actual.1.trans spec.2,actual.2⟩

theorem directed_sizes (plan : Plan) (f : CNF) : countedGraph (graph plan f) (size plan f) := by
  have pinned : countedGraph (graph .pinned f) (size .pinned f) := by
    have h := exact_source f
    have eq : size .pinned f=(exactOrder f,exactArcs f) := by
      unfold size exactOrder exactArcs
      split <;> first | rfl | split <;> rfl
    rw [eq]
    exact h
  by_cases ok : ExactOneEmission.bad f=false
  · by_cases live : 0<f.n
    · have nz : f.n≠0 := by omega
      cases plan with
      | pinned => exact pinned
      | optional =>
        simp only [graph,SatPorts.decision,SatPorts.output,dite_eq_left ok,dite_eq_left live,
          size,ok,nz,Bool.false_eq_true,ite_false,core]
        exact raw f live false
      | terminal =>
        simp only [graph,directed,dite_eq_left ok,dite_eq_left live,size,ok,nz,Bool.false_eq_true,
          ite_false,core]
        have h := raw (tape f) (positive f ok live) true
        obtain ⟨n,m,k⟩ := tape_sizes f ok
        have eq : (3*(tape f).n+3*literals (tape f)+(tape f).clauses.length+1,
            6*(tape f).n+7*literals (tape f)+1) =
            (3*vars f+10*triples f+1,6*vars f+21*triples f+1) := by
          apply Prod.ext <;> dsimp only <;> omega
        rw [← eq]
        exact h
    · have zero : f.n=0 := by omega
      cases plan <;> simp only [graph,directed,SatPorts.decision,SatPorts.exact,SatPorts.output,
        dite_eq_left ok,dite_eq_right live] <;>
        simp only [size,ok,Bool.false_eq_true,ite_false,zero,ite_true,countedGraph] <;> decide
  · have bad := Bool.eq_true_of_ne_false ok
    cases plan <;> simp only [graph,directed,SatPorts.decision,SatPorts.exact,SatPorts.output,
      dite_eq_right ok] <;> simp only [size,bad,ite_true,countedGraph] <;> decide

theorem large (plan : Plan) (f : CNF) (live : 0<f.n) : 2≤(core plan f).1 := by
  cases plan <;> simp only [core,vars] <;> omega

theorem symmetric_sizes (plan : Plan) (f : CNF) :
    let g := sym plan f
    (g.n,(FiniteGraphCounts.edges g.adjacent).length)=undirectedSize plan f := by
  dsimp only
  by_cases zero : f.n=0
  · have reference := exact_undirected_sizes f
    rw [← symmetric_graph f] at reference
    have chosen : sym plan f=symmetricSat.map f := by unfold sym; erw [ite_eq_left zero]
    rw [chosen]
    simp only [undirectedSize,zero,ite_true] at reference ⊢
    exact reference
  · have actual := split_sizes (graph plan f)
    obtain ⟨n,m,_⟩ := directed_sizes plan f
    have eq : ((sym plan f).n,(FiniteGraphCounts.edges (sym plan f).adjacent).length) =
        (((split.map (graph plan f)).val).n,
          (FiniteGraphCounts.edges ((split.map (graph plan f)).val).adjacent).length) := by
      have chosen : sym plan f=toSymmetric.map (graph plan f) := by
        unfold sym; erw [ite_eq_right zero]
      rw [chosen]
      rfl
    rw [eq,actual.2,actual.1,m,n]
    have big := large plan f (by omega)
    cases bad : ExactOneEmission.bad f <;> simp [size,undirectedSize,bad,zero,big]

theorem terminal_saves (f : CNF) :
    let u := ExactOneSizes.nonunit f.clauses
    (core .pinned f).1=(core .terminal f).1+16*pins f+39*u ∧
    (core .pinned f).2=(core .terminal f).2+33*pins f+81*u := by
  have gatesEq : gates f = ExactOneSizes.sourceGates true f + ExactOneSizes.nonunit f.clauses := by
    simp only [gates,ExactOneSizes.sourceGates,ite_true,ExactOneSizes.nonunit]
    generalize f.clauses = xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : 2≤x.length <;> simp [h] <;> omega
  simp only [core,vars,triples]
  omega

end NPFormal.TerminalPort
