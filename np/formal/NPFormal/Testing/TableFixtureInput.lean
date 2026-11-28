import NPFormal.CSP.CSPCNF
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TableFixtureInput
open FiniteDomainTables

abbrev Payload := List (List Nat) × List (List Nat × List (List Nat))

private def parseTable (n : Nat) (p : List Nat × List (List Nat)) :
    Except String {t : Table n // t.scope.Nodup ∧ t.tuples.Nodup ∧ ∀ row∈t.tuples,row.length=t.scope.length} := do
  let indices ← p.1.mapM fun i =>
    if h : i<n then pure (⟨i,h⟩ : Fin n) else throw "scope outside declarations"
  let t : Table n := ⟨indices,p.2⟩
  if shape : t.scope.Nodup ∧ t.tuples.Nodup ∧
      (t.tuples.all fun row => row.length=t.scope.length)=true then
    return ⟨t,shape.1,shape.2.1,fun row seen => of_decide_eq_true (List.all_eq_true.mp shape.2.2 row seen)⟩
  throw "expected normalized table"

def parse (r : Payload) : Except String TableEndpoints.finiteProblem.Instance := do
  if distinct : (r.1.all fun d => decide d.Nodup)=true then
    let rows ← r.2.mapM (parseTable r.1.length)
    let p : Instance :=
      ⟨r.1.length,r.1.get,fun i => of_decide_eq_true (List.all_eq_true.mp distinct _ (List.get_mem _ i)),
        rows.map Subtype.val⟩
    return ⟨p,fun table member => by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
      exact v.property⟩
  throw "expected normalized domains"

private def checkRow (p : Instance) (t : Table p.n) (row : List Nat) : Bool :=
  if size : row.length=t.scope.length then
    (List.finRange t.scope.length).all fun j =>
      (p.domain (t.scope.get j)).contains (row[j.val]'(size.symm ▸ j.isLt))
  else false

private theorem check_legal (p : Instance) (t : Table p.n) (row : List Nat)
    (valid : checkRow p t row=true) : TableLabels.Legal p t row := by
  unfold checkRow at valid
  split at valid
  · next h =>
    refine ⟨h,fun j => ?_⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp valid j (List.mem_finRange j))
  · contradiction

private def typed (p : Instance) : Bool :=
  p.tables.all (fun t => t.tuples.all (checkRow p t))

private theorem checked (p : Instance) (valid : typed p=true) : TableLabels.WellTyped p :=
  fun t included row present => check_legal p t row
    (List.all_eq_true.mp (List.all_eq_true.mp valid t included) row present)

def parseTyped (r : Payload) : Except String CSPCNF.finiteProblem.Instance := do
  let p ← parse r
  if h : typed p.val=true then
    return ⟨p,checked p.val h⟩
  throw "tuple outside domain"

def asBinary (p : CSPCNF.finiteProblem.Instance) : Except String CSPCNF.binaryProblem.Instance :=
  if h : (p.val.val.tables.all fun t => t.scope.length≤2)=true then
    .ok ⟨⟨p.val,fun t included => of_decide_eq_true (List.all_eq_true.mp h t included)⟩,p.property⟩
  else .error "scope exceeds binary width"

end NPFormal.TableFixtureInput
