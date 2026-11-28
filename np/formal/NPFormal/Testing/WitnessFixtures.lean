import Lean.Data.Json
import NPFormal.MemoizedPrograms
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.Testing.WitnessFixtures
open Lean

def bits (n code : Nat) : Fin n → Bool := fun i => code.testBit i.val

def values {n : Nat} (w : Fin n → Bool) : List Bool := (List.finRange n).map w

def code {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

/-- Execute real typed inverse maps; cached data must equal the real encoder. -/
def emit {A : Type} (metadata : List (String × Json)) (f : CNF)
    (e : WitnessEquiv A (Solutions satProblem f)) (sources : List A)
    (describe : A → Json) (data : A → Vector Bool f.n)
    (agreement : ∀ source,MemoizedPrograms.assignment (data source)=(e.encode source).val)
    (forward : Array Json) (codes : List Nat) : IO Unit := do
  let mut sourceRows : Array Json := #[]
  for source in sources do
    let vector := data source
    let image : Solutions satProblem f := ⟨MemoizedPrograms.assignment vector,by
      rw [agreement source]
      exact (e.encode source).property⟩
    sourceRows := sourceRows.push (Json.mkObj [("source",describe source),("image",toJson vector.toList),
      ("source_back",describe (e.decode image))])
  let mut targetRows : Array Json := #[]
  for u in codes do
    let w := bits f.n u
    let _ : Decidable (f.Satisfied w) := decidable_of_iff
      (f.clauses.all (fun row => row.any (fun l => l.eval w))=true) (PalomarBridge.satisfied_iff_all f w).symm
    let mut fields := [("u",toJson u),("accepted",toJson (decide (f.Satisfied w)))]
    if good : f.Satisfied w then
      let target : Solutions satProblem f := ⟨w,good⟩
      let source := e.decode target
      fields := fields++[("decoded",describe source),("target_back",toJson (data source).toList)]
    targetRows := targetRows.push (Json.mkObj fields)
  IO.println (Json.mkObj (metadata++[("forward",Json.arr forward),
    ("sources",Json.arr sourceRows),("targets",Json.arr targetRows)])).compress

end NPFormal.Testing.WitnessFixtures
