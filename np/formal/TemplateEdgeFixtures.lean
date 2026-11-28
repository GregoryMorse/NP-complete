import NPFormal.TemplateCostBounds
import NPFormal.Testing.GraphCases
import Lean.Data.Json
open Lean NPFormal NPFormal.UniformCycleTemplate NPFormal.TemplateEdgeCounts NPFormal.Testing.GraphCases

def codeNumbers {k : Nat} {t : Template k} {g : DirectedSplit.Instance} : Code t g → List Nat
  | .inl p => [0,p.1.val,p.2.val.1.val,p.2.val.2.val]
  | .inr a => [1,a.val.1.val,a.val.2.val]

def emitTemplate (k : Nat) (large : 2≤k) (templateMask n sourceMask : Nat) : IO Unit := do
  let base := graph k false templateMask
  let t : Template k := ⟨base.adjacent,graph_symmetric k templateMask,by
    intro u
    change (graph k false templateMask).adjacent u u=false
    simp [graph]⟩
  let source := graph n true sourceMask
  let g : DirectedSplit.Instance := ⟨n,source.adjacent⟩
  let target := compiledGraph (by omega) t g
  let e := witnesses large t g
  let mut pairs : Array Json := #[]
  for u in List.finRange target.n do
    for v in List.finRange target.n do
      if less : u.val<v.val then
        let mut fields := [("pair",toJson [u.val,v.val]),("accepted",toJson false)]
        if edge : target.adjacent u v=true then
          let w : TargetEdges large t g := ⟨(u,v),less,edge⟩
          let code := e.decode w
          let back := e.encode code
          fields := [("pair",toJson [u.val,v.val]),("accepted",toJson true),
            ("code",toJson (codeNumbers (t:=t) (g:=g) code)),("back",toJson [back.val.1.val,back.val.2.val])]
        pairs := pairs.push (Json.mkObj fields)
  let enumeration : Enumeration (Code t g) := ((finEnumeration g.n).product (FiniteGraphCounts.edgeEnumeration t.adjacent)).sum
    (FiniteGraphCounts.arcEnumeration g.adjacent)
  let mut codes : Array Json := #[]
  for code in enumeration.values do
    let image := e.encode code
    let back := e.decode image
    codes := codes.push (Json.mkObj [("code",toJson (codeNumbers (t:=t) (g:=g) code)),
      ("image",toJson [image.val.1.val,image.val.2.val]),("back",toJson (codeNumbers (t:=t) (g:=g) back))])
  IO.println (Json.mkObj [("k",toJson k),("template",toJson templateMask),("n",toJson n),("source",toJson sourceMask),
    ("target_n",toJson target.n),("template_edges",toJson ((FiniteGraphCounts.edges t.adjacent).map
      (fun edge => [edge.1.val,edge.2.val]))),("target_m",toJson (FiniteGraphCounts.edges target.adjacent).length),
    ("diagonal",toJson ((List.finRange target.n).map (fun u => target.adjacent u u))),
    ("pairs",Json.arr pairs),("codes",Json.arr codes)]).compress

def main : IO Unit := do
  for k in [2,3,4] do
    if large : 2≤k then
      for templateMask in List.range (2^(positions k false).length) do
        for n in List.range 4 do
          for sourceMask in List.range (2^(positions n true).length) do
            emitTemplate k large templateMask n sourceMask
