import DeletionSlackCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionConstantCNF
open TightCoverBudget DeletionCliqueBudget

def blank {n : Nat} : Fin n → Bool := fun _ => false

theorem blank_count (n : Nat) : selectedCount (blank (n:=n))=0 := by
  simp [selectedCount,blank]

theorem blank_of_zero {n : Nat} {w : Fin n → Bool} (none : selectedCount w=0) :
    w=blank := by
  have empty : ((List.finRange n).filter w)=[] := List.length_eq_zero_iff.mp none
  funext i
  cases bit : w i with
  | false => rfl
  | true =>
    have member := List.mem_filter.mpr ⟨List.mem_finRange i,bit⟩
    rw [empty] at member
    cases member

def output (truth : Bool) : CNF := ⟨0,if truth then [] else [[]]⟩

theorem rejects (target : Solutions satProblem (output false)) : False := by
  have valid : (output false).Satisfied target.val := target.property
  have rejectsEmpty := valid ⟨0,by decide⟩
  simp [clauseValues,output] at rejectsEmpty

def singleton : Solutions satProblem (output true) :=
  ⟨blank,fun j => Fin.elim0 j⟩

theorem singleton_unique (target : Solutions satProblem (output true)) : target=singleton := by
  apply Subtype.ext
  funext i
  exact Fin.elim0 i

def narrowed (truth : Bool) : NumericRoutes.threeSatProblem.Instance :=
  ⟨output truth,by
    intro row member
    cases truth with
    | false =>
      change row∈([[]] : List (List (Literal 0))) at member
      have empty : row=[] := List.mem_singleton.mp member
      subst row
      decide
    | true =>
      change row∈([] : List (List (Literal 0))) at member
      cases member⟩

def build {W : Type} (truth : Bool) (codec : WitnessEquiv W (Solutions satProblem (output truth))) :
    DeletionCoverDispatch.Encoding W :=
  ⟨false,output truth,narrowed truth,codec,codec⟩

def reject {W : Type} (impossible : W → False) : DeletionCoverDispatch.Encoding W :=
  build false ⟨fun w => (impossible w).elim,fun w => (rejects w).elim,
    fun w => (impossible w).elim,fun w => (rejects w).elim⟩

def accept {W : Type} (word : W) (unique : ∀ w : W,w=word) : DeletionCoverDispatch.Encoding W :=
  build true ⟨fun _ => singleton,fun _ => word,fun w => (unique w).symm,
    fun w => (singleton_unique w).symm⟩

abbrev SignedWords {n : Nat} (valid : (Fin n → Bool) → Prop) (k : Int) :=
  {w // valid w ∧ (selectedCount w : Int)≤k}

def negative {n : Nat} (valid : (Fin n → Bool) → Prop) (k : Int) (low : k<0) :
    DeletionCoverDispatch.Encoding (SignedWords valid k) :=
  reject (fun w => by have cost := w.property.2; omega)

def zero {n : Nat} (valid : (Fin n → Bool) → Prop) (ok : Bool) (law : ok=true ↔ valid blank) :
    DeletionCoverDispatch.Encoding (SignedWords valid 0) :=
  if live : ok=true then
    accept ⟨blank,law.mp live,by simp [blank_count]⟩
      (fun w => by
        have cost := w.property.2
        exact Subtype.ext (blank_of_zero (by omega)))
  else
    reject (fun w => by
      have cost := w.property.2
      have known := blank_of_zero (w:=w.val) (by omega)
      exact live (law.mpr (known ▸ w.property.1)))

def emptySlots (valid : (Fin 0 → Bool) → Prop) (k : Int) (bound : 0≤k) (validEmpty : valid blank) :
    DeletionCoverDispatch.Encoding (SignedWords valid k) :=
  accept ⟨blank,validEmpty,by simpa [blank_count] using bound⟩
    (fun _ => Subtype.ext (funext fun i => Fin.elim0 i))

theorem core_count_le {n s : Nat} (core : Fin n → Fin s) (oneToOne : Function.Injective core)
    (w : Fin s → Bool) : selectedCount (w ∘ core)≤selectedCount w := by
  let retained := (List.finRange n).filter (w ∘ core)
  have distinct : (retained.map core).Nodup :=
    ((List.nodup_finRange n).filter _).map _ (fun _ _ different eq => different (oneToOne eq))
  have subset : retained.map core ⊆ (List.finRange s).filter w := by
    intro v member
    obtain ⟨i,kept,rfl⟩ := List.mem_map.mp member
    exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp kept).2⟩
  simpa [retained,selectedCount] using distinct.length_le_of_subset subset

def belowFloor {W : Type} {n s q : Nat} (edges : Edges n) (core : Fin n → Fin s)
    (oneToOne : Function.Injective core) (k : Nat)
    (owner : Fin n → Fin q) (complete : cliques edges owner) (low : k<n-q)
    (view : WitnessEquiv W {w // covers edges (w ∘ core) ∧ selectedCount w≤k}) :
    DeletionCoverDispatch.Encoding W :=
  reject (fun raw => by
    let word := view.encode raw
    have floor := cover_floor edges owner complete _ word.property.1
    exact (Nat.not_le_of_lt low)
      (Nat.le_trans floor (Nat.le_trans (core_count_le core oneToOne _) word.property.2)))

def parsedFan {m q : Nat} (raw : Edges m) (k : Nat)
    (owner : Fin (DeletionFanParser.coreLabels raw).length → Fin q)
    (complete : cliques (DeletionFanParser.base raw) owner)
    (low : k<(DeletionFanParser.coreLabels raw).length-q)
    (ok : DeletionFanParser.checked raw k (some owner)=true) (mode : DeletionFan.Mode) :
    DeletionCoverDispatch.Encoding (DeletionFanRaw.RawWords raw mode k) := by
  let cert := DeletionFanParser.certificates raw k (some owner) ok
  have injective : Function.Injective (DeletionFanParser.coreLabels raw).get := by
    intro a b same
    have labeled : (Sum.inl a : DeletionFan.Vertex _) = Sum.inl b :=
      DeletionFanRaw.labels_injective cert.1 same
    exact Sum.inl.inj labeled
  exact belowFloor _ _ injective k owner complete low
    (DeletionFanParser.witnesses raw k (some owner) ok mode)

def certifiedPorts {n m q : Nat} {p : DeletionFan.Fan n} (layout : DeletionAsymmetricPorts.Layout p)
    (raw : Edges m) (vertex : DeletionAsymmetricPorts.Vertex layout → Fin m)
    (arc : DeletionAsymmetricPorts.Arc layout → Fin raw.length) (k : Nat)
    (owner : Fin n → Fin q) (complete : cliques p.edges owner) (low : k<n-q)
    (ok : DeletionProductionViews.portCheck layout raw vertex arc k (some owner)=true) :
    DeletionCoverDispatch.Encoding (DeletionPortRaw.RawWords raw k) := by
  let cert := DeletionProductionViews.portCertificates layout raw vertex arc k (some owner) ok
  let labels := DeletionPortRaw.arcEquiv cert.1
  have injective : Function.Injective (fun v => arc (.internal v)) := by
    intro a b same
    change labels.encode (.internal a)=labels.encode (.internal b) at same
    have recovered := congrArg labels.decode same
    rw [labels.decode_encode,labels.decode_encode] at recovered
    exact DeletionAsymmetricPorts.Arc.internal.inj recovered
  exact belowFloor _ _ injective k owner complete low
    (DeletionProductionViews.portWitnesses layout raw vertex arc k (some owner) ok)

def reciprocal {n q : Nat} (arcs : Edges n) (checked : DeletionBidirectedView.checked arcs=true)
    (owner : Fin n → Fin q) (complete : cliques (DeletionBidirectedView.base arcs) owner)
    (k : Nat) (low : k<n-q) :
    DeletionCoverDispatch.Encoding
      {w // DeletionBidirectedView.Acyclic (fun a b => (a,b)∈arcs) w ∧ (selectedCount w : Int)≤(k : Int)} :=
  belowFloor _ id (fun _ _ h => h) k owner complete low (DeletionSlackCNF.bidirectedView arcs checked k)

def size (f : CNF) : Nat × Nat × Nat × Nat :=
  (f.n,f.clauses.length,(f.clauses.map List.length).sum,TightCoverCNF.width f)

theorem accepted_size : size (output true)=(0,0,0,0) := rfl
theorem rejected_size : size (output false)=(0,1,0,0) := rfl

/-- Every CNF on any number of variables with an empty model inventory
    needs at least one clause. The other three coordinates have lower bound zero. -/
theorem rejected_rows_minimum (f : CNF) (unsat : Solutions satProblem f → False) :
    (output false).clauses.length≤f.clauses.length := by
  cases clauses : f.clauses with
  | nil =>
    apply False.elim
    apply unsat
    have length_zero : f.clauses.length=0 := by simp [clauses]
    exact ⟨blank,fun j => Fin.elim0 (length_zero ▸ j)⟩
  | cons row rest => simp [output]

end NPFormal.DeletionConstantCNF
