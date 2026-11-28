import NPFormal.ORRecurrence
import NPFormal.ModelSuccessor
import NPFormal.TemplateBridge
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer
open NPFormal Lean

def literalJson {n : Nat} (lit : GadgetSubstitution.Signed (Fin n ⊕ Bool)) : Json :=
  let id:=match lit.var with | .inl i => i.val+1 | .inr b => n+if b then 2 else 1
  toJson (if lit.positive then (id : Int) else -(id : Int))

def main : IO Unit := do
  for depth in List.range 9 do
    for low in List.range (2^depth) do
      let bits:=(List.range depth).map low.testBit
      let p:=ORRecurrence.build bits
      IO.println (Json.mkObj [("kind",toJson "cost"),("depth",toJson depth),("low",toJson low),
        ("arity",toJson p.arity),("n",toJson p.variables),("m",toJson p.clauses),("pins",toJson p.pins)]).compress
  for h in List.range 5 do
    for truth in List.range (2^h) do
      let F (a : Fin h) := truth.testBit a.val
      for pinMask in List.range (2^h) do
        let pins (a : Fin h) := pinMask.testBit a.val
        for corner in List.finRange h do
          if proof : F corner=true ∧ pins corner=true ∧ (∀ a, F a=true → pins a=true → a=corner) then
            let e:=ModelSuccessor.equivalence (fun a => F a=true) (fun a => pins a=true) corner
              proof.1 proof.2.1 proof.2.2
            let raw:=(finEnumeration h).product (BooleanGadgets.boolEnumeration.product BooleanGadgets.boolEnumeration)
            let accepts (w : Fin h × Bool × Bool) := F w.1 && (!w.2.2 || (pins w.1 && !w.2.1))
            IO.println (Json.mkObj [("kind",toJson "profile"),("h",toJson h),("truth",toJson truth),
              ("mask",toJson pinMask),("corner",toJson corner.val),
              ("models",toJson ((raw.values.filter accepts).length))]).compress
            for w in raw.values do
              let basic:=[("kind",toJson "valuation"),("h",toJson h),("truth",toJson truth),("mask",toJson pinMask),
                ("corner",toJson corner.val),("a",toJson w.1.val),("free",toJson w.2.1),("selector",toJson w.2.2),
                ("accepted",toJson (accepts w))]
              if valid : accepts w=true then
                let original:=(⟨w,by
                  have hv : F w.1=true ∧ (!w.2.2 || (pins w.1 && !w.2.1))=true := by simpa [accepts] using valid
                  exact ⟨hv.1,by intro yes; simpa [yes] using hv.2⟩⟩ : {x // ModelSuccessor.Valid (fun a => F a=true) (fun a => pins a=true) x})
                let image:=e.encode original
                let branch:=match image with | .inl _ => "pair" | .inr _ => "singleton"
                let a:=match image with | .inl p => p.1.val.val | .inr _ => corner.val
                let b:=match image with | .inl p => p.2 | .inr _ => false
                let back:=e.decode image
                IO.println (Json.mkObj (basic++[("branch",toJson branch),("image_a",toJson a),("image_free",toJson b),
                  ("back_a",toJson back.val.1.val),("back_free",toJson back.val.2.1),("back_selector",toJson back.val.2.2)])).compress
              else IO.println (Json.mkObj basic).compress
  for n in List.range 4 do
    let formula : GadgetSubstitution.Formula (Fin n) :=
      if n==0 then [] else [(List.finRange n).map (fun i => ⟨i,true⟩)]
    let pins:=(List.finRange n).filterMap (fun i => if 0<i.val then some (GadgetSubstitution.Signed.mk i false) else none)
    let target:=ModelSuccessor.rows formula pins
    for u in List.range (2^(n+2)) do
      let a:=TemplateBridge.world n u
      IO.println (Json.mkObj [("kind",toJson "cnf"),("n",toJson n),("code",toJson u),
        ("rows",toJson (target.map (fun row => row.map literalJson))),
        ("accepted",toJson (GadgetSubstitution.evaluate .cnf target (ModelSuccessor.assignment a (u.testBit n) (u.testBit (n+1))))) ]).compress
