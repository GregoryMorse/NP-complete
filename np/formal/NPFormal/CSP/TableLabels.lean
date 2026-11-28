import NPFormal.CSP.OneHotTables
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TableLabels
open FiniteDomainTables GadgetSubstitution OneHotTables

structure Legal (p : Instance) (t : Table p.n) (row : List Nat) : Prop where
  shape : row.length=t.scope.length
  member (j : Fin t.scope.length) :
    row[j.val]'(shape.symm ▸ j.isLt)∈p.domain (t.scope.get j)

def WellTyped (p : Instance) : Prop :=
  ∀ t∈p.tables,∀ row∈t.tuples,Legal p t row

abbrev Columns (p : Instance) (t : Table p.n) :=
  (j : Fin t.scope.length) → Fin (lengths p (t.scope.get j))

def values (p : Instance) (t : Table p.n) (a : Columns p t) : List Nat :=
  List.ofFn (fun j => (p.domain (t.scope.get j)).get (a j))

theorem values_legal (p : Instance) (t : Table p.n) (a : Columns p t) :
    Legal p t (values p t a) where
  shape := List.length_ofFn
  member j := by
    change (List.ofFn (fun j => (p.domain (t.scope.get j)).get (a j)))[j.val]∈_
    rw [List.getElem_ofFn]
    exact List.get_mem _ _

def rowIndices (p : Instance) (t : Table p.n) (row : List Nat) (legal : Legal p t row) :
    Columns p t :=
  fun j => indexLabel p (t.scope.get j) (row[j.val]'(legal.shape.symm ▸ j.isLt)) (legal.member j)

theorem recover_row (p : Instance) (t : Table p.n) (row : List Nat) (legal : Legal p t row) :
    values p t (rowIndices p t row legal)=row := by
  have shape := (values_legal p t (rowIndices p t row legal)).shape
  apply List.ext_getElem (shape.trans legal.shape.symm)
  intro i _ inRow
  have inScope : i<t.scope.length := legal.shape ▸ inRow
  let code := fun j => (p.domain (t.scope.get j)).get (rowIndices p t row legal j)
  have fit : i<(List.ofFn code).length := by rw [List.length_ofFn]; exact inScope
  change (List.ofFn code)[i]'fit=_
  rw [List.getElem_ofFn]
  let j : Fin t.scope.length := ⟨i,inScope⟩
  exact List.getElem_idxOf (rowIndices p t row legal j).isLt

def rowCodes (p : Instance) (t : Table p.n) : Enumeration (Columns p t) :=
  PrivateBlocks.enumeration t.scope.length (fun j => Fin (lengths p (t.scope.get j)))
    (fun j => finEnumeration (lengths p (t.scope.get j)))

def combinations (p : Instance) (t : Table p.n) : Nat :=
  PrivateBlocks.product t.scope.length (fun j => lengths p (t.scope.get j))

def rowUniverse (p : Instance) (t : Table p.n) : List (List Nat) :=
  (rowCodes p t).values.map (values p t)

theorem row_universe_length (p : Instance) (t : Table p.n) :
    (rowUniverse p t).length=combinations p t := by
  rw [rowUniverse,List.length_map]
  simpa only [rowCodes,combinations,finEnumeration,List.length_finRange] using
    PrivateBlocks.enumeration_length t.scope.length (fun j => Fin (lengths p (t.scope.get j)))
      (fun j => finEnumeration (lengths p (t.scope.get j)))

theorem legal_in_universe (p : Instance) (t : Table p.n) (row : List Nat)
    (legal : Legal p t row) : row∈rowUniverse p t :=
  List.mem_map.mpr ⟨rowIndices p t row legal,(rowCodes p t).complete _,recover_row p t row legal⟩

theorem projected_legal (p : Instance) (t : Table p.n) (w : {w // InDomains p w}) :
    Legal p t (t.scope.map w.val) where
  shape := List.length_map _
  member j := by
    rw [List.getElem_map]
    exact w.property (t.scope.get j)

/-- The runtime test only multiplies cardinalities. The finite universe
    appears in the correctness argument and is never enumerated by the encoder. -/
theorem full_table (p : Instance) (t : Table p.n) (nodup : t.tuples.Nodup)
    (legal : ∀ row∈t.tuples,Legal p t row) (full : t.tuples.length=combinations p t)
    (w : {w // InDomains p w}) : t.scope.map w.val∈t.tuples := by
  by_cases found : t.scope.map w.val∈t.tuples
  · exact found
  · exfalso
    have unique : (t.scope.map w.val::t.tuples).Nodup := List.nodup_cons.mpr ⟨found,nodup⟩
    have larger := unique.length_le_of_subset (l₂:=rowUniverse p t) (by
      intro row selected
      rcases List.mem_cons.mp selected with rfl|inRows
      · exact legal_in_universe p t _ (projected_legal p t w)
      · exact legal_in_universe p t _ (legal row inRows))
    rw [List.length_cons,row_universe_length,full] at larger
    omega

def literal (p : Instance) (i : Fin p.n) (label : Nat) (present : label∈p.domain i) :
    Signed (Fin (dimension p)) := ⟨position p i (indexLabel p i label present),true⟩

def rowLiterals (p : Instance) (t : Table p.n) (row : List Nat) (legal : Legal p t row) :
    List (Signed (Fin (dimension p))) :=
  List.ofFn fun j => literal p (t.scope.get j) _ (legal.member j)

theorem row_literals_length (p : Instance) (t : Table p.n) (row : List Nat) (legal : Legal p t row) :
    (rowLiterals p t row legal).length=t.scope.length := List.length_ofFn

theorem row_matches (p : Instance) (t : Table p.n) (row : List Nat) (legal : Legal p t row)
    (w : {w // InDomains p w}) :
    (rowLiterals p t row legal).all (fun l => l.eval ((words p).encode w).val)=true ↔
      row=t.scope.map w.val := by
  have rightWidth : (t.scope.map w.val).length=t.scope.length := List.length_map _
  let a := ((words p).encode w).val
  have entry (j : Fin t.scope.length) :
      (literal p (t.scope.get j) _ (legal.member j)).eval a=true ↔
        row[j.val]'(legal.shape.symm ▸ j.isLt)=w.val (t.scope.get j) := by
    change ((words p).encode w).val
      (position p (t.scope.get j) (indexLabel p (t.scope.get j) _ (legal.member j)))=true ↔ _
    rw [read_label,beq_iff_eq]
  constructor
  · intro accepted
    apply List.ext_getElem (legal.shape.trans rightWidth.symm)
    intro k hRow hScope
    let j : Fin t.scope.length := ⟨k,legal.shape ▸ hRow⟩
    have included : literal p (t.scope.get j) _ (legal.member j)∈rowLiterals p t row legal :=
      List.mem_ofFn.mpr ⟨j,rfl⟩
    rw [List.getElem_map]
    exact (entry j).mp (List.all_eq_true.mp accepted _ included)
  · intro same
    apply List.all_eq_true.mpr
    intro l included
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp included
    apply (entry j).mpr
    have eq := congrArg (fun xs : List Nat => xs[j.val]?) same
    have leftFit : j.val<row.length := legal.shape.symm ▸ j.isLt
    have rightFit : j.val<(t.scope.map w.val).length := rightWidth.symm ▸ j.isLt
    rw [List.getElem?_eq_getElem leftFit,List.getElem?_eq_getElem rightFit,List.getElem_map] at eq
    exact Option.some.inj eq

end NPFormal.TableLabels
