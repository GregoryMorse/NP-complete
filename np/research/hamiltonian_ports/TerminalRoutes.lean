import TerminalBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TerminalPort
open SatCycleSuffixes SatCycleSuffixSizes

inductive End where
  | dhc | uhc | dhp | st | uhp | path | cycle | tsp (zeroOne : Bool)

def pathSize (undirected : Bool) (x : Size) : Size :=
  if 2≤x.1 then
    if undirected then (3*x.1+1,2*x.1+x.2) else (x.1+1,x.2)
  else (2,0)

def tourSize (zeroOne : Bool) (n : Nat) : Size :=
  (n,if zeroOne then n*(n-1)/2+1 else n*(n-1)/2*2+BinaryWidths.width n)

def cost (k : End) (a : Plan) (f : CNF) : Size :=
  match k with
  | .dhc => size a f
  | .uhc | .cycle => undirectedSize a f
  | .dhp | .st => pathSize false (size a f)
  | .uhp | .path => pathSize true (size a f)
  | .tsp z => tourSize z (undirectedSize a f).1

def measured (k : End) (a : Plan) (f : CNF) : Size :=
  match k with
  | .dhc =>
    let g := (graph a f).val
    (g.n,(HamiltonianBounds.arcs g.adjacent).length)
  | .uhc =>
    let g := (forgetSymmetry.map (sym a f)).val
    (g.n,(FiniteGraphCounts.edges g.adjacent).length)
  | .dhp =>
    let g := directedPath.map (graph a f)
    (g.n,(HamiltonianBounds.arcs g.adjacent).length)
  | .st =>
    let g := (fixedPath.map (graph a f)).graph
    (g.n,(HamiltonianBounds.arcs g.adjacent).length)
  | .uhp =>
    let g := (undirectedPath.map (graph a f)).val
    (g.n,(FiniteGraphCounts.edges g.adjacent).length)
  | .path =>
    let g := longestPath.map (undirectedPath.map (graph a f))
    (g.n,(FiniteGraphCounts.edges g.adjacent).length)
  | .cycle =>
    let g := longestCycle.map (sym a f)
    (g.n,(FiniteGraphCounts.edges g.adjacent).length)
  | .tsp z =>
    let g := (HamiltonianCosts.reduction z).map (sym a f)
    (g.n,WeightedTours.payload g)

theorem sizes (k : End) (a : Plan) (f : CNF) : measured k a f=cost k a f := by
  obtain ⟨n,m,loopless⟩ := directed_sizes a f
  have u := symmetric_sizes a f
  have directedEq : measured .dhp a f=pathSize false (size a f) := by
    have d := path_sizes (graph a f) loopless
    simp only [measured]
    rw [d.2,d.1,m,n]
    unfold pathSize
    split <;> rfl
  have undirectedEq : measured .uhp a f=pathSize true (size a f) := by
    have d := undirected_path_sizes (graph a f)
    simp only [measured]
    rw [d.2,d.1,m,n]
    unfold pathSize
    split <;> rfl
  cases k with
  | dhc => exact Prod.ext n m
  | uhc => exact u
  | dhp => exact directedEq
  | st => exact directedEq
  | uhp => exact undirectedEq
  | path =>
    have d := longest_path_sizes (graph a f)
    simp only [measured,cost]
    rw [d.2.2,d.1,m,n]
    unfold pathSize
    split <;> rfl
  | cycle => exact u
  | tsp z =>
    have vertices : (sym a f).n=(undirectedSize a f).1 := congrArg Prod.fst u
    cases z with
    | true =>
      have data := HamiltonianCosts.zero_one_parameters (sym a f)
      exact Prod.ext (data.1.trans vertices)
        (data.2.2.2.2.trans (congrArg (fun x => x*(x-1)/2+1) vertices))
    | false =>
      have data := HamiltonianCosts.metric_parameters (sym a f)
      exact Prod.ext (data.1.trans vertices)
        (data.2.2.2.2.trans (congrArg (fun x => x*(x-1)/2*2+BinaryWidths.width x) vertices))

theorem path_mono (u : Bool) (x y : Size) (h : better x y) :
    better (pathSize u x) (pathSize u y) := by
  unfold better at h
  by_cases a : 2≤x.1 <;> by_cases b : 2≤y.1 <;> cases u <;>
    simp [pathSize,a,b,better] <;> omega

theorem tour_mono (z : Bool) (x y : Nat) (h : x≤y) :
    better (tourSize z x) (tourSize z y) := by
  have bound := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  have bits := BinaryWidths.minimum x _ (BinaryWidths.positive y) (Nat.lt_of_le_of_lt h (BinaryWidths.fits y))
  cases z <;> simp only [tourSize,better,ite_true,Bool.false_eq_true,ite_false] <;> omega

/-- Componentwise optimality in the guarded-port family. The reference may
    use pinned gates. An optional competitor only applies to decision. -/
theorem optimal (k : End) (f g : CNF) (h : Fits f g)
    (a b : Plan) (left : a≠.pinned) (right : b=.optional → a=.optional) :
    better (measured k a f) (measured k b g) := by
  obtain ⟨d,u⟩ := cycle_optimum f g h a b left right
  rw [sizes,sizes]
  cases k with
  | dhc => exact d
  | uhc | cycle => exact u
  | dhp | st => exact path_mono false _ _ d
  | uhp | path => exact path_mono true _ _ d
  | tsp z => exact tour_mono z _ _ u.1

theorem fixed_prefix {P : Problem} (head : ParsimoniousReduction P satProblem)
    (p : P.Instance) (k : End) (strict : Bool) :
    better (measured k .terminal (ClauseMaxSat.emit (ClauseFrontier.output (head.map p)) strict))
           (measured k .pinned (ClauseMaxSat.emit (head.map p) strict)) :=
  optimal k _ _ (raw_minimum (head.map p) strict) _ _ (by decide) (by decide)

theorem fixed_decision {P : Problem} (head : ParsimoniousReduction P satProblem)
    (p : P.Instance) (k : End) (b : Plan) :
    better (measured k .optional (ClauseFrontier.output (head.map p))) (measured k b (head.map p)) :=
  optimal k _ _ (raw_minimum (head.map p) false) _ _ (by decide) (fun _ => rfl)

end NPFormal.TerminalPort
