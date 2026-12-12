import H07Frontend
import AnchorPairProbes
import NPFormal.PrivateLayout
import Lean.Data.Json

open Lean NPFormal PermutationMatrix TraversalSymmetry SupportedArcs

private def singletonWord (A : Type) : WitnessEquiv A (Fin 1 → A) where
  encode a := fun _ => a
  decode w := w ⟨0, by decide⟩
  decode_encode _ := rfl
  encode_decode w := by
    funext i
    apply congrArg w
    apply Fin.ext
    have low := i.isLt
    omega

private def tapes (n : Nat) : (k : Nat) → Enumeration (Fin k → Fin n)
  | 0 => ⟨[fun i => Fin.elim0 i], by simp, fun f => by
      have empty : f = fun i => Fin.elim0 i := by
        funext i
        exact Fin.elim0 i
      simp [empty]⟩
  | k+1 =>
    ((tapes n k).product (finEnumeration n)).map
      (((WitnessEquiv.refl _).product (singletonWord _)).trans (PrivateLayout.join k 1 (Fin n)))

private def permutationTest {n : Nat} (w : Fin n → Fin n) : Bool :=
  ((List.finRange n).all (fun i => (List.finRange n).all (fun j => decide (w i = w j → i = j)))) &&
    ((List.finRange n).all (fun j => (List.finRange n).any (fun i => w i == j)))

private theorem permutation_ok {n : Nat} (w : Fin n → Fin n) :
    permutationTest w = true ↔ Bijection n w := by
  simp only [permutationTest, Bijection, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_finRange, true_implies, true_and, decide_eq_true_eq, beq_iff_eq]

private def perms (n : Nat) : Enumeration (Permutation n) :=
  (FiniteModels.filterEnumeration (tapes n n) permutationTest).map
    ((WitnessEquiv.refl _).restrict _ _ permutation_ok)

private def cycleTest {n : Nat} (large : 2 ≤ n) (a : Adj n) (p : Permutation n) : Bool :=
  (p.val (HamiltonianMatrix.zero n large) == HamiltonianMatrix.zero n large) &&
    ((List.finRange n).all (fun i => a (p.val i) (p.val (HamiltonianMatrix.next i))))

private theorem cycle_ok {n : Nat} (large : 2 ≤ n) (a : Adj n) (p : Permutation n) :
    cycleTest large a p = true ↔ HamiltonianMatrix.Rooted large p.val ∧ HamiltonianMatrix.Traversal a p.val := by
  simp [cycleTest, HamiltonianMatrix.Rooted, HamiltonianMatrix.Traversal, List.all_eq_true, Bool.and_eq_true]

private def cycles {n : Nat} (p : Enumeration (Permutation n)) (large : 2 ≤ n) (a : Adj n) :
    Enumeration (RootedCycles large a) :=
  (FiniteModels.filterEnumeration p (cycleTest large a)).map
    ((WitnessEquiv.refl _).restrict _ _ (cycle_ok large a))

private def selectEdges {A : Type} (t : List A) (mask : Nat) : List A :=
  t.zipIdx.filterMap (fun entry => if mask.testBit entry.2 then some entry.1 else none)

private def symmetricAdj {n : Nat} (edges : List (Fin n × Fin n)) : Adj n :=
  fun u v => decide ((u,v) ∈ edges ∨ (v,u) ∈ edges)

private def fromMask (n mask : Nat) : SymmetricGraphs.Instance :=
  let edges := selectEdges (PermutationMatrix.pairs n) mask
  ⟨n, symmetricAdj edges, fun u v => by simp [symmetricAdj, or_comm]⟩

private def arcData {n : Nat} (a : Adj n) : List (List Nat) :=
  (HamiltonianBounds.arcs a).map (fun p => [p.1.val, p.2.val])

private def orders {n : Nat} {large : 2 ≤ n} {a : Adj n}
    (inventory : Enumeration (RootedCycles large a)) : List (List Nat) :=
  inventory.values.map (fun p => (List.finRange n).map (fun i => (p.val.val i).val))

private def pruningStats {n : Nat} {large : 2 ≤ n} {a : Adj n}
    (inventory : Enumeration (RootedCycles large a)) : List Nat := Id.run do
  let original := HamiltonianBounds.arcs a
  let used := HamiltonianBounds.arcs (support inventory)
  let mut equalCount := 0
  let mut discrepancies := 0
  for mask in List.range (2^original.length) do
    let retained := selectEdges original mask
    let b : Adj n := fun u v => decide ((u,v) ∈ retained)
    let accepted := inventory.values.filter (fun p => cycleTest large b p.val)
    let equal := accepted.length == inventory.values.length
    let contains := used.all (fun arc => decide (arc ∈ retained))
    equalCount := equalCount + equal.toNat
    discrepancies := discrepancies + (equal != contains).toNat
  return [2^original.length, equalCount, discrepancies]

private def word {n : Nat} (p : Permutation n) : List Nat :=
  (List.finRange n).map (fun i => (p.val i).val)

private def canonicalTest {n : Nat} (large : 3 ≤ n) {a : Adj n}
    (p : RootedCycles (show 2 ≤ n by omega) a) : Bool :=
  let short : 2 ≤ n := by omega
  decide ((p.val.val (HamiltonianMatrix.first n short)).val < (p.val.val (HamiltonianMatrix.last n short)).val)

private def canonicalInventory {n : Nat} (large : 3 ≤ n) {a : Adj n}
    (p : Enumeration (RootedCycles (show 2 ≤ n by omega) a)) :
    Enumeration (CanonicalCycles large a) :=
  (FiniteModels.filterEnumeration p (canonicalTest large)).map
    ((WitnessEquiv.refl _).restrict _ _ (fun x => by
      change canonicalTest large x = true ↔ HamiltonianMatrix.Oriented (show 2 ≤ n by omega) x.val.val
      simp only [canonicalTest, HamiltonianMatrix.Oriented, decide_eq_true_eq]))

private def triangleFixture {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (symmetric : ∀ u v, a u v = a v u)
    (inventory : Enumeration (Permutation n))
    (reps : Enumeration (RootedCycles (show 2 ≤ n by omega) a)) : Json :=
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  let w : Fin n := ⟨2, by omega⟩
  have uv : u ≠ v := fun eq => by
    have impossible : (0 : Nat) = 1 := congrArg Fin.val eq
    omega
  have uw : u ≠ w := fun eq => by
    have impossible : (0 : Nat) = 2 := congrArg Fin.val eq
    omega
  have vw : v ≠ w := fun eq => by
    have impossible : (1 : Nat) = 2 := congrArg Fin.val eq
    omega
  let mask := PairLocalTriangle.permission u v w
  let target := PairLocalDecision.masked mask a
  let targetCycles := cycles inventory (show 2 ≤ n by omega) target
  let same := canonicalInventory large reps
  let (forwardRows, backwardRows) :=
    if within : n ≤ 5 then
      let code := PairLocalExact.exactWitnesses large mask a symmetric
        (PairLocalTriangle.unique_small large within u v w uv uw vw)
      let forward := same.values.map (fun p =>
        let q := code.encode p
        [word p.val.val, word q.val, word (code.decode q).val.val])
      let backward := targetCycles.values.map (fun q =>
        let p := code.decode q
        [word q.val, word p.val.val, word (code.encode p).val])
      (forward, backward)
    else ([], [])
  Json.mkObj [("arcs", toJson (arcData target)), ("cut", toJson (PairLocalSizes.cut u v w a)),
    ("cycles", toJson (orders targetCycles)), ("forward", toJson forwardRows),
    ("backward", toJson backwardRows)]

private def lowDegreeFixture (g : SymmetricGraphs.Instance)
    (source : List (H07Frontend.SourceSolutions g)) : Json :=
  let anchor := if positive : 0 < g.n then
    let a := H07Frontend.anchor g.adjacent positive
    [a.val, (H07Frontend.neighbors g.adjacent a).length]
  else []
  let result := match H07Frontend.compile g with
    | none => Json.null
    | some out =>
      let trips := source.map (fun p =>
        let q := out.witnesses.encode p
        let back := out.witnesses.decode q
        [word p.val, word q.val, word back.val, word (out.witnesses.encode back).val])
      Json.mkObj [("size", toJson out.target.n), ("arcs", toJson (arcData out.target.adjacent)),
        ("trips", toJson trips)]
  Json.mkObj [("anchor", toJson anchor), ("result", result)]

private def fixture (n mask : Nat) (all : Option (Enumeration (Permutation n))) : Json :=
  let source := fromMask n mask
  let target := BidirectedHamiltonian.targetGraph source
  let basic := [("n", toJson n), ("mask", toJson mask), ("size", toJson target.n),
    ("arcs", toJson (arcData target.adjacent))]
  let extra := if large : 3 ≤ n then
    match all with
    | none => [("lowDegree", lowDegreeFixture source [])]
    | some inventory =>
      let reps := cycles inventory (show 2 ≤ n by omega) source.adjacent
      let pruned := reps.map (supportCodec reps)
      let canonical := canonicalInventory large reps
      let sourceCycles := canonical.values.map (BidirectedHamiltonian.sourceWitnesses source large).decode
      [("support", toJson (arcData (support reps))), ("cycles", toJson (orders reps)),
        ("prunedCycles", toJson (orders pruned)),
        ("triangle", triangleFixture large source.adjacent source.symmetric inventory reps),
        ("lowDegree", lowDegreeFixture source sourceCycles),
        ("prunings", toJson (if n ≤ 4 then pruningStats reps else ([] : List Nat)))]
  else [("support", toJson ([] : List (List Nat))), ("cycles", toJson ([] : List (List Nat))),
    ("prunedCycles", toJson ([] : List (List Nat))), ("prunings", toJson ([] : List Nat)),
    ("lowDegree", lowDegreeFixture source [])]
  Json.mkObj (basic ++ extra)

private def pairProbeFixtures (n : Nat) (large : 3 ≤ n) : List Json := Id.run do
  let anchor : Fin n := ⟨n-1, by omega⟩
  let mut output := []
  for degree in List.range n do
    if live : 2 ≤ degree ∧ degree < n then
      let row := (List.finRange n).filter (fun v => decide (v.val < degree))
      have off : anchor ∉ row := by
        intro hit
        have lower := of_decide_eq_true (List.mem_filter.mp hit).2
        change n - 1 < degree at lower
        omega
      for (x,y) in PermutationMatrix.pairs n do
        if includes : x ∈ row ∧ y ∈ row ∧ x ≠ y then
          have xa : x ≠ anchor := fun eq => off (eq ▸ includes.1)
          have ya : y ≠ anchor := fun eq => off (eq ▸ includes.2.1)
          let head := [y,anchor,x]
          have unique : head.Nodup := by simp [head, ya, includes.2.2.symm, xa.symm]
          let p := HamiltonianPrefix.order head unique
          let a := AnchorPairProbes.extend p anchor row
          output := Json.mkObj [("n", toJson n), ("anchor", toJson anchor.val),
            ("neighbors", toJson (row.map Fin.val)), ("pair", toJson [x.val,y.val]),
            ("arcs", toJson (arcData a))] :: output
  return output.reverse

def main : IO Unit := do
  for n in List.range 6 do
    let all := if n < 3 then none else some (perms n)
    let pairs := (PermutationMatrix.pairs n).length
    for mask in List.range (2^pairs) do
      IO.println (fixture n mask all).compress
  -- The six-vertex ring 0,3,1,4,2,5 avoids all edges of the marked triangle.
  let six := some (perms 6)
  IO.println (fixture 6 3284 six).compress
  -- A unique degree-three anchor at vertex one of a positive graph.
  IO.println (fixture 6 32671 six).compress
  -- Two disjoint four-cliques. Python independently checks the empty counts.
  IO.println (fixture 8 264249735 none).compress
  for n in List.range 7 do
    if large : 3 ≤ n then
      for probe in pairProbeFixtures n large do
        IO.println probe.compress
