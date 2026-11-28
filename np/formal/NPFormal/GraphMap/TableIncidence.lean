import NPFormal.GraphMap.IncidenceWitnesses
import NPFormal.GraphMap.SplitProduct
import NPFormal.GraphMap.TypedIncidence
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TableIncidence
open FiniteDomainTables IncidenceWitnesses HiddenTableCodec TypedIncidence

abbrev order (p : Instance) := p.n+p.tables.length
def variableId (p : Instance) (v : Fin p.n) : Fin (order p) := v.castAdd p.tables.length
def tableId (p : Instance) (t : Fin p.tables.length) : Fin (order p) := t.natAdd p.n

def variableType (p : Instance) (v : Fin p.n) : Type := Fin (p.domain v).length
def tableType (p : Instance) (t : Fin p.tables.length) : Type := Fin (p.tables.get t).tuples.length
def labelType (p : Instance) := SplitProduct.type (variableType p) (tableType p)

def layout (p : Instance) : WitnessEquiv (Choice p) ((i : Fin (order p)) → labelType p i) :=
  SplitProduct.choices (variableType p) (tableType p)

def readVariable (p : Instance) (v : Fin p.n) (x : labelType p (variableId p v)) : variableType p v :=
  SplitProduct.left_type (variableType p) (tableType p) v ▸ x

def readTable (p : Instance) (t : Fin p.tables.length) (x : labelType p (tableId p t)) :
    tableType p t :=
  SplitProduct.right_type (variableType p) (tableType p) t ▸ x

def needed (p : Instance) : Required (order p) := fun i j =>
  ∃ v t,i=variableId p v ∧ j=tableId p t ∧ v∈(p.tables.get t).scope

def links (p : Instance) : TypedSpine.Links (labelType p) := fun i j a b =>
  ∃ (v : Fin p.n) (t : Fin p.tables.length) (iv : i=variableId p v) (jt : j=tableId p t),
    v∈(p.tables.get t).scope ∧ ∀ c : Fin (p.tables.get t).scope.length,
      (p.tables.get t).scope.get c=v →
      ((p.domain v).get (readVariable p v (iv ▸ a)),(readTable p t (jt ▸ b)).val) ∈
        tuplesAt (p.tables.get t) c

theorem links_needed (p : Instance) (i j : Fin (order p)) (a : labelType p i) (b : labelType p j)
    (edge : links p i j a b) : needed p i j := by
  obtain ⟨v,t,iv,jt,scope,_⟩ := edge
  exact ⟨v,t,iv,jt,scope⟩

theorem variable_injective (p : Instance) {a b : Fin p.n}
    (same : variableId p a=variableId p b) : a=b := by
  apply Fin.ext
  exact congrArg (fun j : Fin (order p) => j.val) same

theorem table_injective (p : Instance) {a b : Fin p.tables.length}
    (same : tableId p a=tableId p b) : a=b := by
  apply Fin.ext
  have equal := congrArg Fin.val same
  change p.n+a.val=p.n+b.val at equal
  exact Nat.add_left_cancel equal

theorem left_before_right (p : Instance) (v : Fin p.n) (t : Fin p.tables.length) :
    (variableId p v).val<(tableId p t).val := by
  change v.val<p.n+t.val
  have h := v.isLt
  omega

theorem indexed (p : Instance) (f : (i : Fin (order p)) → labelType p i) :
    consistent p ((layout p).decode f) ↔ Agrees (needed p) (links p) f := by
  constructor
  · intro ok i j _ required
    obtain ⟨v,t,iv,jt,scope⟩ := required
    subst i j
    refine ⟨v,t,rfl,rfl,scope,?_⟩
    intro c position
    have atColumn := ok t c
    let word := ((labelCodes p).decode ((layout p).decode f).1).val
    change (word v,((layout p).decode f).2 t |>.val) ∈ tuplesAt (p.tables.get t) c
    change (word ((p.tables.get t).scope.get c),_ ) ∈ _ at atColumn
    simpa only [position] using atColumn
  · intro agrees t c
    let v := (p.tables.get t).scope.get c
    have scope : v∈(p.tables.get t).scope := List.get_mem _ _
    have req : needed p (variableId p v) (tableId p t) := ⟨v,t,rfl,rfl,scope⟩
    have edge := agrees _ _ (left_before_right p v t) req
    obtain ⟨u,b,iv,jt,_,coherent⟩ := edge
    have variables := variable_injective p iv
    have tables := table_injective p jt
    subst u b
    exact coherent c rfl

def entries (p : Instance) (norm : HiddenTableLayout.Normalized p) :
    WitnessEquiv (Solutions problem p)
      {f : (i : Fin (order p)) → labelType p i // Agrees (needed p) (links p) f} :=
  (IncidenceWitnesses.witnesses p norm).trans
    ((layout p).restrict _ _ (fun c => by
      have eq := indexed p ((layout p).encode c)
      rwa [(layout p).decode_encode] at eq))

def witnesses (p : Instance) (norm : HiddenTableLayout.Normalized p) :
    WitnessEquiv (Solutions problem p)
      {f : Pattern (order p) → TypedSpine.Slot (order p) (labelType p) //
        Preserves (needed p) (links p) f} :=
  (entries p norm).trans (homWitnesses (needed p) (links p))

end NPFormal.TableIncidence
