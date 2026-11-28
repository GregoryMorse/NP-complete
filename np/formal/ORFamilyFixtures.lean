import NPFormal.ORFamily
import NPFormal.CountedProjection
import NPFormal.IsolatedOR6
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer
open NPFormal Lean

def wanted (mode : Nat) (a : Bool) : Bool := mode==2 || mode==1 && a

def emitSource (n code : Nat) : IO Unit := do
  let a:=TemplateBridge.world n code
  let basic:=[("kind",toJson "or-source"),("n",toJson n),("code",toJson code),("accepted",toJson (ORFamily.source n a))]
  if h : ORFamily.source n a=true then
    let model:=(⟨a,h⟩ : {x // ORFamily.source n x=true})
    let index:=(ORFamily.indexEquivalence n).encode model
    let back:=(ORFamily.indexEquivalence n).decode index
    IO.println (Json.mkObj (basic++[("index",toJson index.val),("back",toJson (BitCodes.encode n back.val))])).compress
  else IO.println (Json.mkObj basic).compress

def main : IO Unit := do
  for n in List.range 9 do
    for code in List.range (2^n) do emitSource n code
  for n in [16,64,128] do
    for code in [0,1,2^(n-1),2^n-1] do emitSource n code
  for a in List.range 5 do
    for code in List.range (2^(2*a)) do
      let x:=TemplateBridge.world (2*a) code
      let basic:=[("kind",toJson "even-step"),("a",toJson a),("code",toJson code),("accepted",toJson (ORFamily.source (2*a) x))]
      if h : ORFamily.source (2*a) x=true then
        let e:=ORFamily.evenIndex a
        let image:=e.encode ⟨x,h⟩
        let back:=e.decode image
        IO.println (Json.mkObj (basic++[("left",toJson (BitCodes.encode a image.1.val)),
          ("right",toJson image.2.val),("back",toJson (BitCodes.encode (2*a) back.val))])).compress
      else IO.println (Json.mkObj basic).compress
  for t in List.range 11 do
    IO.println (Json.mkObj [("kind",toJson "doubling-cost"),("t",toJson t),
      ("arity",toJson (2^t)),("variables",toJson (ORFamily.doublingVariables t))]).compress
  for u in List.finRange 64 do
    let basic:=[("kind",toJson "or6-source"),("code",toJson u.val),("accepted",toJson (IsolatedOR6.source u))]
    if h : IsolatedOR6.source u=true then
      let out:=IsolatedOR6.codeEquivalence.encode ⟨u,h⟩
      IO.println (Json.mkObj (basic++[("image",toJson out.val.val),
        ("back",toJson (IsolatedOR6.codeEquivalence.decode out).val.val)])).compress
    else IO.println (Json.mkObj basic).compress
  for v in List.finRange 128 do
    let basic:=[("kind",toJson "or6-target"),("code",toJson v.val),("accepted",toJson (IsolatedOR6.target v))]
    if h : IsolatedOR6.target v=true then
      let image:=IsolatedOR6.codeEquivalence.decode ⟨v,h⟩
      IO.println (Json.mkObj (basic++[("image",toJson image.val.val),
        ("back",toJson (IsolatedOR6.codeEquivalence.encode image).val.val)])).compress
    else IO.println (Json.mkObj basic).compress
    for phase in [false,true] do
      let basic:=[("kind",toJson "or6-strict"),("code",toJson v.val),("phase",toJson phase),
        ("accepted",toJson (IsolatedOR6.target v))]
      if h : IsolatedOR6.target v=true then
        let raw:=((⟨v,h⟩ : {c // IsolatedOR6.target c=true}),phase)
        let image:=IsolatedOR6.strictCodeEquivalence.encode raw
        let back:=IsolatedOR6.strictCodeEquivalence.decode image
        IO.println (Json.mkObj (basic++[("image",toJson image.1.val.val),("tag",toJson image.2.val),
          ("back",toJson back.1.val.val),("back_phase",toJson back.2)])).compress
      else IO.println (Json.mkObj basic).compress
  for h in List.range 5 do
    for truth in List.range (2^(2*h)) do
      let block (x : Bool) (y : Fin h) : Bool := truth.testBit ((if x then h else 0)+y.val)
      let q:=CountedProjection.weight (finEnumeration h) block
      for mode in List.range 3 do
        let weight (x : Bool) := if wanted mode x then q x else 0
        let raw:=BooleanGadgets.boolEnumeration.product (finEnumeration h)
        let count:=(raw.values.filter (fun p => wanted mode p.1 && block p.1 p.2)).length
        IO.println (Json.mkObj [("kind",toJson "projection-profile"),("h",toJson h),("truth",toJson truth),("mode",toJson mode),
          ("weight_false",toJson (q false)),("weight_true",toJson (q true)),("models",toJson count),
          ("tag_count",toJson (CountedProjection.enumeration BooleanGadgets.boolEnumeration weight).values.length),
          ("weight_sum",toJson (([false,true].map weight).sum))]).compress
        let e:=CountedProjection.table (finEnumeration h) block (fun x => wanted mode x=true)
        for point in raw.values do
          let basic:=[("kind",toJson "projection-valuation"),("h",toJson h),("truth",toJson truth),("mode",toJson mode),
            ("public",toJson point.1),("private",toJson point.2.val),("accepted",toJson (wanted mode point.1 && block point.1 point.2))]
          if valid : (wanted mode point.1 && block point.1 point.2)=true then
            let original:=(⟨point,by simpa using valid⟩ : CountedProjection.Models (fun x => wanted mode x=true) (fun x y => block x y=true))
            let image:=e.encode original
            let back:=e.decode image
            IO.println (Json.mkObj (basic++[("image",toJson image.1.val),("tag",toJson image.2.val),
              ("back_public",toJson back.val.1),("back_private",toJson back.val.2.val)])).compress
          else IO.println (Json.mkObj basic).compress
  for n in List.range 6 do
    for mask in List.range (2^n) do
      let p:=TemplateBridge.world n mask
      for code in List.range (2^n) do
        let a:=TemplateBridge.world n code
        let e:=SupportCompression.split p
        let image:=e.encode a
        IO.println (Json.mkObj [("kind",toJson "support-split"),("n",toJson n),("mask",toJson mask),("code",toJson code),
          ("used",toJson (SupportCompression.size p)),("free",toJson (SupportCompression.size (fun i => !p i))),
          ("used_code",toJson (BitCodes.encode _ image.1)),("free_code",toJson (BitCodes.encode _ image.2)),
          ("back",toJson (BitCodes.encode n (e.decode image)))]).compress
