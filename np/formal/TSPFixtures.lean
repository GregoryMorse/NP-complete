import NPFormal.Testing.TourCases
import Lean.Data.Json
open Lean NPFormal NPFormal.PermutationMatrix NPFormal.Testing.GraphCases

def matrix (g : WeightedTours.Instance) : List (List Nat) :=
  (List.finRange g.n).map (fun u => (List.finRange g.n).map (g.weight u))

def emitHamiltonianCost (n mask : Nat) : IO Unit := do
  let table := graph n false mask
  let g : SymmetricGraphs.Instance := ⟨n,table.adjacent,graph_symmetric n mask⟩
  let metric := HamiltonianCosts.output false g
  let zero := HamiltonianCosts.output true g
  let em := (HamiltonianCosts.reduction false).witnesses g
  let ez := (HamiltonianCosts.reduction true).witnesses g
  let mut rows : Array Json := #[]
  for u in List.range (n^n) do
    let p := orders n u
    let mut fields := [("u",toJson u),("order",toJson (codeOrder p)),("source",toJson false),
      ("metric",toJson false),("zero",toJson false)]
    let _ := bijDecision p
    if bij : Bijection n p then
      let permutation : Permutation n := ⟨p,bij⟩
      let _ := NPFormal.Testing.GraphCases.acceptDecision (SymmetricGraphs.graph g) permutation
      let _ := NPFormal.Testing.TourCases.acceptDecision metric permutation
      let _ := NPFormal.Testing.TourCases.acceptDecision zero permutation
      fields := [("u",toJson u),("order",toJson (codeOrder p)),
        ("source",toJson (decide (HamiltonianEncoding.accepts (SymmetricGraphs.graph g) permutation))),
        ("metric",toJson (decide (WeightedTours.accepts metric permutation))),
        ("zero",toJson (decide (WeightedTours.accepts zero permutation))),
        ("metric_cost",toJson (WeightedTours.cost metric permutation)),("zero_cost",toJson (WeightedTours.cost zero permutation))]
      if valid : HamiltonianEncoding.accepts (SymmetricGraphs.graph g) permutation then
        let w : Solutions SymmetricGraphs.problem g := ⟨permutation,valid⟩
        let m := em.encode w
        let z := ez.encode w
        fields := fields++[("metric_image",toJson (codeOrder m.val.val)),("metric_back",toJson (codeOrder (em.decode m).val.val)),
          ("zero_image",toJson (codeOrder z.val.val)),("zero_back",toJson (codeOrder (ez.decode z).val.val))]
      if valid : WeightedTours.accepts metric permutation then
        let w : Solutions WeightedTours.problem metric := ⟨permutation,valid⟩
        let source := em.decode w
        fields := fields++[("metric_source",toJson (codeOrder source.val.val)),
          ("metric_rebuilt",toJson (codeOrder (em.encode source).val.val))]
      if valid : WeightedTours.accepts zero permutation then
        let w : Solutions WeightedTours.problem zero := ⟨permutation,valid⟩
        let source := ez.decode w
        fields := fields++[("zero_source",toJson (codeOrder source.val.val)),
          ("zero_rebuilt",toJson (codeOrder (ez.encode source).val.val))]
    rows := rows.push (Json.mkObj fields)
  IO.println (Json.mkObj [("kind",toJson "hamiltonian"),("n",toJson n),("mask",toJson mask),
    ("metric_weights",toJson (matrix metric)),("zero_weights",toJson (matrix zero)),
    ("metric_budget",toJson metric.budget),("zero_budget",toJson zero.budget),
    ("metric_weight_bits",toJson metric.weightBits),("zero_weight_bits",toJson zero.weightBits),
    ("metric_budget_bits",toJson metric.budgetBits),("zero_budget_bits",toJson zero.budgetBits),
    ("metric_payload",toJson (WeightedTours.payload metric)),("zero_payload",toJson (WeightedTours.payload zero)),
    ("values",Json.arr rows)]).compress

def emitCosts (n u base : Nat) : IO Unit := do
  let values := (List.range n).map (fun i => u/5^i%5)
  let total := FiniteRegions.mass values id
  let residual := FiniteRegions.mass values (fun value => value-base)
  let budgets := (List.range 25).map (fun budget => Json.mkObj [("budget",toJson budget),
    ("original",toJson (decide (total≤budget))),
    ("normalized",toJson (decide (residual≤budget-n*base)))])
  IO.println (Json.mkObj [("kind",toJson "cost"),("n",toJson n),("u",toJson u),("base",toJson base),
    ("values",toJson values),("cost",toJson total),("residual",toJson residual),
    ("minimum",toJson (values.all (fun value => decide (base≤value)))),
    ("tight",toJson (decide (total≤n*base))),("constant",toJson (values.all (fun value => value==base))),
    ("budgets",toJson budgets)]).compress

def emitTight (a b c : Fin 4) (budget : Fin 16) : IO Unit := do
  let g := NPFormal.Testing.TourCases.triangle a b c budget
  let base := NPFormal.Testing.TourCases.minimum a b c
  let support := WeightedTours.support g base
  let mut rows : Array Json := #[]
  for u in List.range 27 do
    let p := orders 3 u
    let mut fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson false)]
    let _ := bijDecision p
    if bij : Bijection 3 p then
      let permutation : Permutation 3 := ⟨p,bij⟩
      let _ := NPFormal.Testing.TourCases.acceptDecision g permutation
      fields := [("u",toJson u),("order",toJson (codeOrder p)),
        ("accepted",toJson (decide (WeightedTours.accepts g permutation))),
        ("cost",toJson (WeightedTours.cost g permutation))]
      if tight : g.budget=g.n*base then
        let _ := NPFormal.Testing.GraphCases.acceptDecision support permutation
        let tightCase : WeightedTours.TightInstance := ⟨g,base,NPFormal.Testing.TourCases.triangle_lower a b c budget,tight⟩
        let e := WeightedTours.tightReduction.witnesses tightCase
        fields := fields++[("support",toJson (decide (HamiltonianEncoding.accepts support permutation)))]
        if valid : WeightedTours.accepts g permutation then
          let w : Solutions WeightedTours.tightProblem tightCase := ⟨permutation,valid⟩
          let image := e.encode w
          fields := fields++[("image",toJson (codeOrder image.val.val)),
            ("source_back",toJson (codeOrder (e.decode image).val.val))]
        if valid : HamiltonianEncoding.accepts support permutation then
          let w : Solutions HamiltonianEncoding.problem support := ⟨permutation,valid⟩
          let source := e.decode w
          fields := fields++[("source",toJson (codeOrder source.val.val)),
            ("target_back",toJson (codeOrder (e.encode source).val.val))]
    else if _ : g.budget=g.n*base then
      fields := fields++[("support",toJson false)]
    rows := rows.push (Json.mkObj fields)
  IO.println (Json.mkObj [("kind",toJson "tight"),("weights",toJson [a.val,b.val,c.val]),("budget",toJson budget.val),
    ("base",toJson base),("tight",toJson (decide (g.budget=g.n*base))),
    ("below",toJson (decide (g.budget<g.n*base))),("support_edges",toJson ((FiniteGraphCounts.edges support.adjacent).map
      (fun e => [e.1.val,e.2.val]))),("values",Json.arr rows)]).compress

def main : IO Unit := do
  for n in List.range 5 do
    for mask in List.range (2^(positions n false).length) do emitHamiltonianCost n mask
  let cycle := ((positions 5 false).zipIdx.filter (fun p => p.1.2.val=(p.1.1.val+1)%5 || p.1.1.val=(p.1.2.val+1)%5)).foldl
    (fun mask p => mask+2^p.2) 0
  for mask in [0,2^(positions 5 false).length-1,cycle] do emitHamiltonianCost 5 mask
  let powers := (List.range 128).flatMap (fun i => [2^(i+1)-1,2^(i+1),2^(i+1)+1])
  for n in uniqueCodes ((List.range 257)++powers) do
    IO.println (Json.mkObj [("kind",toJson "width"),("n",toJson n),("bits",toJson (BinaryWidths.width n))]).compress
  for n in List.range 5 do
    for u in List.range (5^n) do
      for base in List.range 6 do emitCosts n u base
  for a in List.finRange 4 do
    for b in List.finRange 4 do
      for c in List.finRange 4 do
        for budget in List.finRange 16 do emitTight a b c budget
