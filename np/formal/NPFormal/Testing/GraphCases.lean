import NPFormal.HamiltonianBounds
import NPFormal.BitCodes
open NPFormal.GadgetSubstitution NPFormal.PermutationMatrix NPFormal.HamiltonianEncoding NPFormal.HamiltonianBounds
namespace NPFormal.Testing.GraphCases

def bits (n u : Nat) : Fin n → Bool := fun i => u.testBit i.val

def orders (n u : Nat) : Fin n → Fin n := fun i =>
  ⟨u / n^i.val % n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def bijDecision {n : Nat} (p : Fin n → Fin n) : Decidable (Bijection n p) := by
  unfold Bijection
  infer_instance

def acceptDecision (g : Instance) (p : Permutation g.n) : Decidable (accepts g p) := by
  by_cases large : (if g.directed then 2 else 3)≤g.n
  · rw [accepts,dite_eq_left large]
    unfold HamiltonianMatrix.Valid HamiltonianMatrix.Rooted HamiltonianMatrix.Traversal HamiltonianMatrix.Oriented
    infer_instance
  · rw [accepts,dite_eq_right large]
    infer_instance

def matrixDecision (n : Nat) (a : Fin n → Fin n → Bool) : Decidable (MatrixValid n a) := by
  unfold MatrixValid ExactlyOne
  infer_instance

def positions (n : Nat) (directed : Bool) : List (Fin n × Fin n) :=
  if directed then (List.finRange n).flatMap (fun u =>
    ((List.finRange n).filter (fun v => u != v)).map (fun v => (u,v))) else pairs n

def graph (n : Nat) (directed : Bool) (mask : Nat) : Instance :=
  ⟨n,directed,fun u v => if u==v then false else
    mask.testBit ((positions n directed).idxOf (if directed || u.val<v.val then (u,v) else (v,u)))⟩

theorem graph_symmetric (n mask : Nat) (u v : Fin n) :
    (graph n false mask).adjacent u v=(graph n false mask).adjacent v u := by
  by_cases same : u=v
  · subst v; rfl
  have different : u.val≠v.val := fun h => same (Fin.ext h)
  by_cases less : u.val<v.val
  · have other : ¬v.val<u.val := by omega
    simp [graph,same,Ne.symm same,less,other]
  · have other : v.val<u.val := by omega
    simp [graph,same,Ne.symm same,less,other]

def codeOrder {n : Nat} (p : Fin n → Fin n) : List Nat := (List.ofFn p).map Fin.val

def codeFormula (f : NPFormal.CNF) : List (List Int) := f.clauses.map (List.map (fun l =>
  if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)))

def codeUpstream (f : Complexity.SAT.CNF) : List (List Int) := f.map (List.map (fun l =>
  if l.positive then Int.ofNat (l.var+1) else -Int.ofNat (l.var+1)))

def matrixBits (n : Nat) (p : Fin n → Fin n) : Fin (n*n) → Bool := fun i =>
  if positive : 0<n then i.val/n == (p ⟨i.val%n,Nat.mod_lt _ positive⟩).val else false

/-- Preserve the first-occurrence inventory while avoiding quadratic list
    deduplication in the larger sampled assignment families. -/
def uniqueCodes (codes : List Nat) : List Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut result : Array Nat := #[]
  for code in codes do
    unless seen.contains code do
      seen := seen.insert code
      result := result.push code
  return result.toList

def samples (g : Instance) (f : NPFormal.CNF) (inline : Bool) : List Nat :=
  let width := if inline then (FlatCompiler.output f).1 else f.n
  if g.n≤3 then List.range (2^width) else
    let base := (List.range (g.n^g.n)).map (fun u =>
      let a : Fin f.n → Bool := fun i => if h : i.val<g.n*g.n then matrixBits g.n (orders g.n u) ⟨i.val,h⟩ else false
      if inline then BitCodes.encode (FlatCompiler.output f).1 (FlatCompiler.encoding f a) else BitCodes.encode f.n a)
    uniqueCodes (0::(2^width-1)::((List.range width).map (fun i => 2^i)) ++
      base.flatMap (fun u => u::((List.range width).map (fun i => u ^^^ 2^i))))


end NPFormal.Testing.GraphCases
