import NPFormal.IsolatedOR5
import NPFormal.OR5ClauseBound
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer
open NPFormal Lean

def emitDensity (n : Nat) (rows : GadgetSubstitution.Formula (Fin n)) : IO Unit := do
  let coded := rows.map (List.map (fun l => if l.positive then (l.var.val+1 : Int) else -(l.var.val+1 : Int)))
  IO.println (Json.mkObj [("kind",toJson "density"),("n",toJson n),("clauses",toJson coded),
    ("width",toJson ((rows.map List.length).foldl max 0)),
    ("models",toJson (CountCubes.count (GadgetSubstitution.evaluate .cnf rows)))]).compress

def main : IO Unit := do
  for n in List.range 5 do
    for code in List.range (3^n) do
      let requirement (i : Fin n) : Option Bool := match code / 3^i.val % 3 with
        | 0 => none | 1 => some false | _ => some true
      for a in (CanonicalColumns.columns n).values do
        IO.println (Json.mkObj [("kind",toJson "cube"),("n",toJson n),("code",toJson code),
          ("input",toJson ((List.finRange n).map a)),("free",toJson (CountCubes.free requirement)),
          ("models",toJson (CountCubes.count (CountCubes.agrees requirement))),
          ("accepted",toJson (CountCubes.agrees requirement a))]).compress
  for u in List.finRange 32 do
    let basic := [("kind",toJson "source"),("code",toJson u.val),("accepted",toJson (IsolatedOR5.source u))]
    if h : IsolatedOR5.source u = true then
      let adapter := WitnessEquiv.restrict (BitCodes.equivalence 5) (fun a => IsolatedOR5.sourceVector a = true)
        (fun c => IsolatedOR5.source c = true) (fun _ => Iff.rfl)
      let vector := adapter.decode ⟨u,h⟩
      let image := IsolatedOR5.vectorEquivalence.encode vector
      let back := IsolatedOR5.vectorEquivalence.decode image
      IO.println (Json.mkObj (basic ++ [("image",toJson (BitCodes.encode 6 image.val)),
        ("back",toJson (BitCodes.encode 5 back.val))])).compress
    else IO.println (Json.mkObj basic).compress
  for v in List.finRange 64 do
    let basic := [("kind",toJson "target"),("code",toJson v.val),("accepted",toJson (IsolatedOR5.target v))]
    if h : IsolatedOR5.target v = true then
      let model := (⟨v,h⟩ : {c // IsolatedOR5.target c = true})
      let image := IsolatedOR5.codeEquivalence.decode model
      IO.println (Json.mkObj (basic ++ [("image",toJson image.val.val),
        ("back",toJson (IsolatedOR5.codeEquivalence.encode image).val.val)])).compress
    else IO.println (Json.mkObj basic).compress
    for phase in [false,true] do
      let basic := [("kind",toJson "strict"),("code",toJson v.val),("phase",toJson phase),
        ("accepted",toJson (IsolatedOR5.target v))]
      if h : IsolatedOR5.target v = true then
        let raw := ((⟨v,h⟩ : {c // IsolatedOR5.target c = true}),phase)
        let image := IsolatedOR5.strictCodeEquivalence.encode raw
        let back := IsolatedOR5.strictCodeEquivalence.decode image
        IO.println (Json.mkObj (basic ++ [("image",toJson image.1.val.val),("tag",toJson image.2.val),
          ("back",toJson back.1.val.val),("back_phase",toJson back.2)])).compress
      else IO.println (Json.mkObj basic).compress
  for n in List.range 4 do
    let library := (List.range (3^n)).map (fun code => (List.finRange n).filterMap (fun i =>
      match code / 3^i.val % 3 with
      | 0 => none | 1 => some (⟨i,true⟩ : GadgetSubstitution.Signed (Fin n))
      | _ => some ⟨i,false⟩))
    emitDensity n []
    for row in library do emitDensity n [row]
    for i in List.finRange library.length do
      for j in List.finRange library.length do
        if i.val ≤ j.val then emitDensity n [library[i],library[j]]
  for a in List.range 4 do
    for b in List.range 4 do
      for c in List.range 4 do
        for ab in List.range 4 do
          for ac in List.range 4 do
            for bc in List.range 4 do
              for t in List.range 4 do
                if ThreeClauseSpectrum.feasible a b c ab ac bc t then
                  for p in [false,true] do
                    for q in [false,true] do
                      for r in [false,true] do
                        if (ab != 0 || p) && (ac != 0 || q) && (bc != 0 || r) then
                          IO.println (Json.mkObj [("kind",toJson "signature"),
                            ("sizes",toJson [a,b,c,ab,ac,bc,t]),("flags",toJson [p,q,r]),
                            ("count",toJson (ThreeClauseSpectrum.value a b c ab ac bc t p q r))]).compress
