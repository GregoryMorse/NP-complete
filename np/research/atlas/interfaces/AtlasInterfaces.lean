import AtlasAmounts
import AtlasColors
import AtlasMatch
import AtlasPrices
import AtlasTriples
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasInterfaces
open Lean AtlasPairs

def checkFin (n x : Nat) : Except String (Fin n) :=
  if h : x < n then .ok ⟨x,h⟩ else .error "Index out of range"

def triple (n : Nat) : List Nat → Except String (MatchingPorts.Triple n n n)
  | [i,j,k] => return (← checkFin n i,← checkFin n j,← checkFin n k)
  | _ => .error "Expected three positions"

def edges {n : Nat} (xs : List (Pair n)) := toJson (xs.map fun (a,b) => [a.val,b.val])

def matching (mode : Nat) (p : MatchingPorts.Perfect) : Json :=
  match mode with
  | 0 =>
    let q := (MatchingPorts.toX3C.map p).cover
    .arr #[toJson q.elements, toJson (q.rows.map fun row => row.map Fin.val)]
  | 1 =>
    let q := MatchingPorts.toThreshold.map p
    .arr #[toJson [q.layout.x,q.layout.y,q.layout.z],toJson q.bound,
      toJson (q.layout.rows.map fun (a,b,c) => [a.val,b.val,c.val])]
  | _ =>
    let kind := if mode == 2 then SubsetDuality.Kind.independent else if mode == 3 then .clique else .cover
    let q := (AtlasMatch.route kind).map p
    .arr #[toJson q.graph.n,toJson q.bound,edges (FiniteGraphCounts.edges q.graph.adjacent)]

def adj (masks : List Nat) (i j : Fin masks.length) := (masks.get i).testBit j.val

def undirected (xs : List Nat) : SymmetricGraphs.Instance :=
  ⟨xs.length,fun u v => adj xs u v || adj xs v u,fun _ _ => Bool.or_comm _ _⟩

def colorGraph (xs : List Nat) : ColorTableBridge.Graph where
  n := xs.length
  edges := FiniteGraphCounts.edges (adj xs)
  forward _ mem := ((member _ _ _).mp mem).1
  distinct := distinct _

def color (mode : Nat) (xs data : List Nat) : Except String Json := do
  let g := colorGraph xs
  if mode == 7 then
    let q := RawColorWords.includeThree.map (undirected xs)
    return .arr #[toJson q.graph.n,toJson q.palette,edges (FiniteGraphCounts.edges q.graph.adjacent)]
  if h : g.n = data.length then
    let val (i : Fin g.n) := data.get (i.cast h)
    if mode == 5 then
      let code (i : Fin g.n) := if v : val i < 3 then some (⟨val i,v⟩ : Fin 3) else none
      let q := AtlasColors.gm02.map (⟨g,code⟩ : ColorTableBridge.Precolored)
      return .arr #[toJson q.graph.n,edges q.graph.edges,toJson (List.ofFn q.domains)]
    let domain (i : Fin g.n) := (List.range 3).filter fun c => (val i).testBit c
    let p : ColorTableBridge.Lists := ⟨g,domain,fun _ => List.nodup_range.filter _,
      fun _ _ mem => List.mem_range.mp (List.mem_filter.mp mem).1⟩
    let q := AtlasColors.gm03.map p
    let fixed := (List.finRange q.graph.n).filterMap fun i => (q.fixed i).map fun c => [i.val,c.val]
    return .arr #[toJson q.graph.n,edges q.graph.edges,toJson fixed]
  else throw "Color data width mismatch"

def prices (p : AtlasPrices.Plan) : Json :=
  let q := AtlasPrices.output p
  let tape := List.ofFn fun i => List.ofFn (q.weight i)
  .arr #[toJson q.n,toJson q.weightBits,toJson q.budget,toJson q.budgetBits,
    toJson (WeightedTours.payload q),toJson tape]

def tour (mode s t : Nat) (xs : List Nat) : Except String Json := do
  match mode with
  | 8 => return prices (AtlasPrices.cycle (undirected xs))
  | 9 => return prices (AtlasPrices.directed ⟨xs.length,adj xs⟩)
  | 10 =>
    let g : NativePathPrefix.Input := ⟨⟨xs.length,false,(undirected xs).adjacent⟩,
      fun _ => (undirected xs).symmetric⟩
    return prices (AtlasPrices.path g rfl)
  | _ =>
    let g : FixedCyclePaths.Instance := ⟨⟨xs.length,true,adj xs⟩,
      ← checkFin xs.length s,← checkFin xs.length t⟩
    return prices (AtlasPrices.pinned g rfl)

def triples (one : Bool) (n : Nat) (rs : List (MatchingPorts.Triple n n n)) : Except String Json :=
  let p : TripleBridge.Input := ⟨n, rs.map fun (a,b,c) => ⟨⟨a,true⟩,⟨b,true⟩,⟨c,true⟩⟩⟩
  if h : (AtlasTriples.src one).wellFormed p = true then
    let q := ((AtlasTriples.route one).map ⟨p,h⟩).val
    .ok (.arr #[toJson q.n,toJson (q.tape.map fun t => t.literals.map LocalTupleClauses.signedCode)])
  else .error "Bad positive triple"

def sumInput (xs : List Nat) (b : Nat) : NumericILP.SumInstance :=
  let r : AtlasScale.Row xs.length := ⟨xs.get,b⟩
  ⟨xs.length,xs.get,b,AtlasScale.bits r,BinaryWidths.width b,UnsignedFields.positive _,
    BinaryWidths.positive _,AtlasScale.fit r,BinaryWidths.fits _⟩

def sumData (p : NumericILP.SumInstance) : Json :=
  .arr #[toJson (List.ofFn p.items),toJson p.target,toJson p.itemBits,toJson p.targetBits]

def partData (p : PartitionSum.Instance) : Json :=
  .arr #[toJson (List.ofFn p.items),toJson p.itemBits]

def sackData (p : NumericILP.KnapsackInstance) : Json :=
  .arr #[toJson (List.ofFn p.weights),toJson (List.ofFn p.profits),toJson p.capacity,toJson p.goal,
    toJson p.weightBits,toJson p.profitBits,toJson p.capacityBits,toJson p.goalBits]

def fromPart (mode : Nat) (xs : List Nat) : Except String Json :=
  let r : AtlasScale.Row xs.length := ⟨xs.get,0⟩
  if h : ∀ i, 0 < xs.get i then
    let p : PartitionSum.Instance := ⟨xs.length,xs.get,AtlasScale.bits r,UnsignedFields.positive _,
      AtlasScale.fit r,h⟩
    if mode == 14 then .ok (sumData (AtlasAmounts.toSum.map p))
    else if mode == 15 then .ok (sackData (AtlasAmounts.toKnapsack.map p))
    else .ok (partData (AtlasAmounts.partition p))
  else .error "Partition items must be positive"

def sack (a b : Nat) (xs ys : List Nat) : Except String Json :=
  if h : xs.length = ys.length then
    let r : AtlasScale.Row xs.length := ⟨xs.get,a⟩
    let s : AtlasScale.Row xs.length := ⟨fun i => ys.get (i.cast h),b⟩
    let p : NumericILP.KnapsackInstance :=
      ⟨xs.length,r.a,s.a,a,b,AtlasScale.bits r,AtlasScale.bits s,BinaryWidths.width a,BinaryWidths.width b,
        UnsignedFields.positive _,UnsignedFields.positive _,BinaryWidths.positive _,BinaryWidths.positive _,
        AtlasScale.fit r,AtlasScale.fit s,BinaryWidths.fits _,BinaryWidths.fits _⟩
    .ok (sackData (AtlasAmounts.knapsack p))
  else .error "Knapsack width mismatch"

def parse (input : List (List Nat)) : Except String Json := do
  match input with
  | [[16,b],xs] => return partData (AtlasAmounts.toPartition.map (sumInput xs b))
  | [[18,b],xs] => return sumData (AtlasAmounts.sum (sumInput xs b))
  | [m,n] :: rows =>
    let rs ← rows.mapM (triple n)
    if m == 12 || m == 13 then return ← triples (m == 12) n rs
    if h : rs.Nodup then return matching m ⟨n,rs,h⟩
    else throw "Repeated matching choice"
  | [[m],xs,ys] => color m xs ys
  | [[19,a,b],xs,ys] => sack a b xs ys
  | [[m,s,t],xs] => tour m s t xs
  | [[m],xs] => fromPart m xs
  | _ => throw "Malformed test packet"

def replay (file : String) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let cases ← IO.ofExcept (fromJson? (α := List (List (List Nat))) json)
  for xs in cases do
    let result ← IO.ofExcept (parse xs)
    IO.println result.compress

end NPFormal.AtlasInterfaces
