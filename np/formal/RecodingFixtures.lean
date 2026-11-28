import NPFormal.IsolatedOR4
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer
open Lean NPFormal NPFormal.IsolatedOR4

def main : IO Unit := do
  for u in List.finRange 16 do
    let basic := [("kind",toJson "source"),("code",toJson u.val),("accepted",toJson (source u))]
    if h : source u = true then
      let adapter := WitnessEquiv.restrict (BitCodes.equivalence 4) (fun a => sourceVector a = true)
        (fun c => source c = true) (fun _ => Iff.rfl)
      let vector := adapter.decode ⟨u,h⟩
      let out := vectorEquivalence.encode vector
      let back := vectorEquivalence.decode out
      IO.println (Json.mkObj (basic ++ [("image",toJson (BitCodes.encode 5 out.val)),
        ("back",toJson (BitCodes.encode 4 back.val))])).compress
    else IO.println (Json.mkObj basic).compress
  for v in List.finRange 32 do
    let basic := [("kind",toJson "target"),("code",toJson v.val),("accepted",toJson (target v))]
    if h : target v = true then
      let model := (⟨v,h⟩ : {c // target c = true})
      let image := codeEquivalence.decode model
      IO.println (Json.mkObj (basic ++ [("image",toJson image.val.val),
        ("back",toJson (codeEquivalence.encode image).val.val)])).compress
    else IO.println (Json.mkObj basic).compress
    for tag in [false,true] do
      let basic := [("kind",toJson "strict"),("code",toJson v.val),("phase",toJson tag),("accepted",toJson (target v))]
      if h : target v = true then
        let raw := ((⟨v,h⟩ : {c // target c = true}),tag)
        let image := strictCodeEquivalence.encode raw
        let back := strictCodeEquivalence.decode image
        IO.println (Json.mkObj (basic ++ [("image",toJson image.1.val.val),("tag",toJson image.2.val),
          ("back",toJson back.1.val.val),("back_phase",toJson back.2)])).compress
      else IO.println (Json.mkObj basic).compress
  for a in List.range 4 do
    for b in List.range 4 do
      for r in List.range (min a b + 1) do
        for compatible in [false,true] do
          if r != 0 || compatible then
            IO.println (Json.mkObj [("kind",toJson "pair"),("a",toJson a),("b",toJson b),
              ("overlap",toJson r),("compatible",toJson compatible),("count",toJson (pairCount a b r compatible))]).compress
