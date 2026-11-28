import NPFormal.RepresentationExamples
import NPFormal.BitCodes
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer
open NPFormal Lean
open RepresentationChecker

def checkerHolds : Holds := fun c u => c.testBit u

def main : IO Unit := do
  for worlds in [[],[0],[0,1],[0,0,1]] do
    for library in List.range 16 do
      let pool := (List.range 4).filter (fun c => library.testBit c)
      for projection in List.range 2 do
        let project := fun u => if projection = 0 then 0 else u
        for wanted in List.range 4 do
          let relation := fun x => wanted.testBit x
          let todo := (List.range 2).filter relation
          for (required,maximum) in [(1,none),(1,some 1),(2,some 2),(0,some 0)] do
            IO.println (Json.mkObj [("kind",toJson "representation"),("worlds",toJson worlds),
              ("pool",toJson pool),("projection",toJson projection),("wanted",toJson wanted),
              ("required",toJson required),("maximum",toJson maximum),
              ("infeasible",toJson (check checkerHolds worlds (List.range 2) project relation required maximum todo pool))]).compress
  for n in List.range 9 do
    for u in List.range (2^n) do
      let a := TemplateBridge.world n u
      IO.println (Json.mkObj [("kind",toJson "code"),("width",toJson n),("value",toJson u),
        ("bits",toJson ((List.finRange n).map a)),("encoded",toJson (BitCodes.encode n a))]).compress
  for n in [16,64,128] do
    for u in [0,1,2^n-1,2^(n-1),2^(n-1)-1] do
      let a := TemplateBridge.world n u
      IO.println (Json.mkObj [("kind",toJson "code"),("width",toJson n),("value",toJson u),
        ("bits",toJson ((List.finRange n).map a)),("encoded",toJson (BitCodes.encode n a))]).compress

  for (name,worlds,holds,size) in [
      ("ExactOne3",TripleCatalogues.ExactOne3Worlds,TripleCatalogues.ExactOne3Holds,27),
      ("ExactOne4",TripleCatalogues.ExactOne4Worlds,TripleCatalogues.ExactOne4Holds,65),
      ("ExactOne5",TripleCatalogues.ExactOne5Worlds,TripleCatalogues.ExactOne5Holds,131),
      ("AnchoredNAE4",TripleCatalogues.AnchoredNAE4Worlds,TripleCatalogues.AnchoredNAE4Holds,29),
      ("AnchoredNAE5",TripleCatalogues.AnchoredNAE5Worlds,TripleCatalogues.AnchoredNAE5Holds,61)] do
    IO.println (Json.mkObj [("kind",toJson "catalogue"),("name",toJson name),("worlds",toJson worlds),
      ("values",toJson ((List.range size).map (fun c => worlds.map (holds c))))]).compress
  for (name,worlds,project,wanted) in [
      ("orExactOneH0",RepresentationExamples.orExactOneH0Worlds,RepresentationExamples.orExactOneH0Project,RepresentationExamples.orExactOneH0Wanted),
      ("orExactOneH1",RepresentationExamples.orExactOneH1Worlds,RepresentationExamples.orExactOneH1Project,RepresentationExamples.orExactOneH1Wanted),
      ("orExactOneH2",RepresentationExamples.orExactOneH2Worlds,RepresentationExamples.orExactOneH2Project,RepresentationExamples.orExactOneH2Wanted),
      ("xorExactOneH0",RepresentationExamples.xorExactOneH0Worlds,RepresentationExamples.xorExactOneH0Project,RepresentationExamples.xorExactOneH0Wanted),
      ("xorExactOneH1",RepresentationExamples.xorExactOneH1Worlds,RepresentationExamples.xorExactOneH1Project,RepresentationExamples.xorExactOneH1Wanted),
      ("xorExactOneH2",RepresentationExamples.xorExactOneH2Worlds,RepresentationExamples.xorExactOneH2Project,RepresentationExamples.xorExactOneH2Wanted),
      ("xorNAEH1",RepresentationExamples.xorNAEH1Worlds,RepresentationExamples.xorNAEH1Project,RepresentationExamples.xorNAEH1Wanted),
      ("xorNAEH2",RepresentationExamples.xorNAEH2Worlds,RepresentationExamples.xorNAEH2Project,RepresentationExamples.xorNAEH2Wanted)] do
    IO.println (Json.mkObj [("kind",toJson "profile"),("name",toJson name),("worlds",toJson worlds),
      ("project",toJson (worlds.map project)),("wanted",toJson ((List.range 16).map wanted))]).compress
