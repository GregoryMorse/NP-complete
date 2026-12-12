import SteinerCNF
import SortedTourProbes
import RawColorProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace NPFormal.SteinerCNFProbes
open Lean CSPRouteProbes WeightedSteiner
open OrderedEdgeConnectivity (Edge)

def graphEdges (n tape : Nat) : List (Edge n) :=
  FiniteGraphCounts.edges (Testing.GraphCases.graph n false tape).adjacent

def input (n tape terminals b weights budget : Nat) (positive : 0<b) : Instance where
  n := n
  edges := graphEdges n tape
  forward e mem := (PermutationMatrix.mem_pairs n e.1 e.2).mp (List.mem_filter.mp mem).1
  simple := (SortedTourMask.pairs_distinct n).filter _
  terminal v := terminals.testBit v.val
  weight i := (weights/(2^b)^i.val)%(2^b)
  budget := budget
  weightBits := b
  budgetBits := BinaryWidths.width budget
  weightPositive := positive
  budgetPositive := BinaryWidths.positive _
  weightsFit _ := Nat.mod_lt _ (Nat.two_pow_pos _)
  budgetFits := BinaryWidths.fits _

def packet (p : Instance) : Json :=
  Json.mkObj [("n",toJson p.n),("edges",toJson (p.edges.map fun (u,v) => (u.val,v.val))),
    ("terminals",toJson (((List.finRange p.n).filter p.terminal).map Fin.val)),
    ("weights",toJson (List.ofFn p.weight)),("budget",toJson p.budget),("weight_bits",toJson p.weightBits),
    ("budget_bits",toJson p.budgetBits)]

def checked (p : Instance) (bits : Bits p) : Bool :=
  let es := selected p bits
  let audit := ForestAccounting.scan es (seed p)
  let reached := fun u v => audit.2 u==audit.2 v
  let verts := (List.finRange p.n).filter (active p bits)
  verts.all (fun u => verts.all (reached u)) && (audit.1==es.length) && decide (cost p bits≤p.budget)

theorem checked_iff (p : Instance) (bits : Bits p) : checked p bits=true ↔ accepts p bits := by
  have reach (u v : Fin p.n) :=
    OrderedEdgeConnectivity.labels_correct (selected p bits) u v
  have cycle := ForestAccounting.scan_no_closure [] (selected p bits) (seed p) (OrderedEdgeConnectivity.initial_correct p.n)
  simp only [checked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_filter,List.mem_finRange,true_and,
    ForestAccounting.scan_labels,seed,reach,cycle,decide_eq_true_eq,accepts,connected]
  exact and_congr_left (fun _ => and_congr
    ⟨fun h u v a b => h u a v b,fun h u a v b => h u v a b⟩ cycle)

def words (p : Instance) : List (Solutions problem p) :=
  (List.range (2^p.edges.length)).filterMap (fun code =>
    let bits : Bits p := fun i => code.testBit i.val
    if h : checked p bits=true then some ⟨bits,(checked_iff p bits).mp h⟩ else none)

def view (xs : List Instance) : View problem where
  samples := xs
  data := packet
  worlds p := 2^p.edges.length
  models := words
  word _ w := toJson (List.ofFn w.val)

def replay (id : String) (narrow : Bool) (p : Instance) : IO Unit := do
  let built := SteinerCNF.compile p narrow
  let data := view [p]
  let witness := (words p).map (fun w =>
    let y := built.witnesses.encode w
    Json.arr #[data.word p w,toJson (List.ofFn y.val),data.word p (built.witnesses.decode y)])
  IO.println (Json.mkObj [("id",toJson id),("source",packet p),
    ("target",NumericRouteProbes.dataCNF built.formula),("witnesses",toJson witness)]).compress

end NPFormal.SteinerCNFProbes
