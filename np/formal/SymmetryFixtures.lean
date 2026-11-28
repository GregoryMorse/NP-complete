import NPFormal.BidirectedHamiltonian
import NPFormal.Testing.GraphCases
import Lean.Data.Json
open NPFormal NPFormal.PermutationMatrix NPFormal.HamiltonianMatrix
open NPFormal.TraversalSymmetry NPFormal.Testing.GraphCases Lean

def emitGeneric (n fcode mask : Nat) : IO Unit := do
  let f := orders n fcode
  let canonical := fun i : Fin n => mask.testBit i.val=true
  let _ : DecidablePred canonical := fun _ => inferInstanceAs (Decidable (_=true))
  let _ : Decidable (∀ i, canonical (f i) ↔ ¬canonical i) := by unfold canonical; infer_instance
  let inv := decide (∀ i, f (f i)=i)
  let tog := decide (∀ i, canonical (f i) ↔ ¬canonical i)
  let mut worlds : Array Json := #[]
  let mut products : Array Json := #[]
  for i in List.finRange n do
    let mut fields := [("i",toJson i.val),("flip",toJson (f i).val),("twice",toJson (f (f i)).val),
      ("canonical",toJson (mask.testBit i.val)),("flip_canonical",toJson (mask.testBit (f i).val))]
    if involutive : ∀ i, f (f i)=i then
      if toggle : ∀ i, canonical (f i) ↔ ¬canonical i then
        let e := InvolutionNormalization.witnesses f involutive canonical toggle
        let tagged := e.encode i
        fields := fields++[("normal",toJson tagged.1.val.val),("tag",toJson tagged.2),("back",toJson (e.decode tagged).val)]
        if valid : canonical i then
          for tag in [false,true] do
            let source := e.decode (⟨i,valid⟩,tag)
            let back := e.encode source
            products := products.push (Json.mkObj [("normal",toJson i.val),("tag",toJson tag),
              ("world",toJson source.val),("back_normal",toJson back.1.val.val),("back_tag",toJson back.2)])
    worlds := worlds.push (Json.mkObj fields)
  IO.println (Json.mkObj [("kind",toJson "involution"),("n",toJson n),("fcode",toJson fcode),("mask",toJson mask),
    ("involutive",toJson inv),("toggle",toJson tog),("worlds",Json.arr worlds),("products",Json.arr products)]).compress

def emitOrbits (n : Nat) (large : 2≤n) : IO Unit := do
  let adjacent := fun u v : Fin n => u != v
  for u in List.range (n^n) do
    let p := orders n u
    let _ := bijDecision p
    if bij : Bijection n p then
      let permutation : Permutation n := ⟨p,bij⟩
      have trace : Traversal adjacent permutation.val := by
        intro i
        apply bne_iff_ne.mpr
        intro same
        exact next_ne large i ((bij.1 _ _ same).symm)
      let r := rotation large adjacent
      let normal := r.encode ⟨permutation,trace⟩
      let back := r.decode normal
      let mut fields := [("kind",toJson "orbit"),("n",toJson n),("u",toJson u),("order",toJson (codeOrder p)),
        ("rotation_normal",toJson (codeOrder normal.1.val.val)),("rotation_tag",toJson normal.2.val),
        ("rotation_back",toJson (codeOrder back.val.val)),("reverse",toJson (codeOrder (reverse permutation).val))]
      if three : 3≤n then
        have symmetric : ∀ u v, adjacent u v=adjacent v u := by
          intro u v
          by_cases same : u=v
          · subst v; rfl
          · exact (bne_iff_ne.mpr same).trans (bne_iff_ne.mpr (Ne.symm same)).symm
        let d := dihedral three adjacent symmetric
        let tagged := d.encode ⟨permutation,trace⟩
        fields := fields++[("dihedral_normal",toJson (codeOrder tagged.1.val.val.val)),
          ("dihedral_tag",toJson tagged.2.val),("dihedral_back",toJson (codeOrder (d.decode tagged).val.val))]
        let _ : Decidable (Rooted large permutation.val) := by unfold Rooted; infer_instance
        if rooted : Rooted large permutation.val then
          let e := reversal three adjacent symmetric
          let tagged := e.encode ⟨permutation,rooted,trace⟩
          fields := fields++[("reversal_normal",toJson (codeOrder tagged.1.val.val.val)),
            ("reversal_tag",toJson tagged.2),("reversal_back",toJson (codeOrder (e.decode tagged).val.val))]
      IO.println (Json.mkObj fields).compress

def emitBidirected (n mask : Nat) : IO Unit := do
  let graph := graph n false mask
  let g : BidirectedHamiltonian.Instance := ⟨n,graph.adjacent,graph_symmetric n mask⟩
  let target := BidirectedHamiltonian.targetGraph g
  let e := BidirectedHamiltonian.reduction.witnesses g
  let mut source : Array Json := #[]
  for u in List.range (n^n) do
    let p := orders n u
    let mut fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson false)]
    let _ := bijDecision p
    if bij : Bijection n p then
      let permutation : Permutation n := ⟨p,bij⟩
      let _ := acceptDecision (BidirectedHamiltonian.sourceGraph g) permutation
      if valid : HamiltonianEncoding.accepts (BidirectedHamiltonian.sourceGraph g) permutation then
        let w : Solutions BidirectedHamiltonian.problem g := ⟨permutation,valid⟩
        let images := (List.finRange 2).map (fun tag =>
          let image := e.decode (w,tag)
          let back := e.encode image
          Json.mkObj [("tag",toJson tag.val),("image",toJson (codeOrder image.val.val)),
            ("back",toJson (codeOrder back.1.val.val)),("back_tag",toJson back.2.val)])
        fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson true),("images",toJson images)]
    source := source.push (Json.mkObj fields)
  let mut destinations : Array Json := #[]
  for u in List.range (target.n^target.n) do
    let p := orders target.n u
    let mut fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson false)]
    let _ := bijDecision p
    if bij : Bijection target.n p then
      let permutation : Permutation target.n := ⟨p,bij⟩
      let _ := acceptDecision target permutation
      if valid : HamiltonianEncoding.accepts target permutation then
        let w : Solutions HamiltonianEncoding.problem target := ⟨permutation,valid⟩
        let tagged := e.encode w
        fields := [("u",toJson u),("order",toJson (codeOrder p)),("accepted",toJson true),
          ("source",toJson (codeOrder tagged.1.val.val)),("tag",toJson tagged.2.val),
          ("back",toJson (codeOrder (e.decode tagged).val.val))]
    destinations := destinations.push (Json.mkObj fields)
  IO.println (Json.mkObj [("kind",toJson "bidirected"),("n",toJson n),("mask",toJson mask),
    ("edges",toJson ((FiniteGraphCounts.edges graph.adjacent).map (fun e => [e.1.val,e.2.val]))),
    ("source_arcs",toJson ((HamiltonianBounds.arcs graph.adjacent).map (fun e => [e.1.val,e.2.val]))),
    ("target_n",toJson target.n),("target_arcs",toJson ((HamiltonianBounds.arcs target.adjacent).map (fun e => [e.1.val,e.2.val]))),
    ("source",Json.arr source),("target",Json.arr destinations)]).compress

def main : IO Unit := do
  for n in List.range 5 do
    for f in List.range (n^n) do
      for mask in List.range (2^n) do emitGeneric n f mask
  for n in [2,3,4,5,6] do
    if large : 2≤n then emitOrbits n large
  for n in List.range 5 do
    for mask in List.range (2^(positions n false).length) do emitBidirected n mask
  let identity : Permutation 2 := ⟨id,fun _ _ h => h,fun i => ⟨i,rfl⟩⟩
  IO.println (Json.mkObj [("kind",toJson "guard"),("name",toJson "two-cycle-fixed-reversal"),
    ("order",toJson (codeOrder identity.val)),("reverse",toJson (codeOrder (reverse identity).val)),
    ("oriented",toJson (@decide (Oriented (by decide : 2≤2) identity.val) (by unfold Oriented; infer_instance)))]).compress
  let identity3 : Permutation 3 := ⟨id,fun _ _ h => h,fun i => ⟨i,rfl⟩⟩
  let adjacent := fun u v : Fin 3 => next u == v
  let trace : (Fin 3 → Fin 3) → Bool := fun p => (List.finRange 3).all (fun i => adjacent (p i) (p (next i)))
  IO.println (Json.mkObj [("kind",toJson "guard"),("name",toJson "asymmetric-reversal"),
    ("forward",toJson (trace identity3.val)),("reverse",toJson (trace (reverse identity3).val))]).compress
