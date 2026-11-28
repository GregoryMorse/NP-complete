import NPFormal.SubsetSwitch
import NPFormal.SubsetILPBounds
import NPFormal.FiniteBooleanCounts
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.SubsetFieldWidths
open SubsetDuality SubsetRows VertexSubsets BooleanSwitch

def emitted (kind : Kind) (p : Instance) (keep : Bool) (mask : Fin p.graph.n → Bool) :=
  BooleanSwitch.output (rowOutput kind p keep) mask

theorem zero_output (kind : Kind) (p : Instance) (keep : Bool) :
    emitted kind p keep (fun _ => false)=rowOutput kind p keep :=
  BooleanSwitch.zero_pack p.graph.n (rows kind p keep)

def edgeCoefficientPositive (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) : Bool :=
  (conflicts kind p).any (fun e => if isCover kind then mask e.1 || mask e.2 else !(mask e.1) || !(mask e.2))

def cardinalCoefficientPositive (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) : Bool :=
  (List.finRange p.graph.n).any (fun i => if isCover kind then !(mask i) else mask i)

def edgeRHSPositive (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) : Bool :=
  (conflicts kind p).any (fun e => if isCover kind then mask e.1 && mask e.2 else !(mask e.1) && !(mask e.2))

def shiftedBound (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) : Int :=
  if isCover kind then p.bound-(card mask : Int) else (card mask : Int)-p.bound

def coefficientWidth (kind : Kind) (p : Instance) (keep : Bool) (mask : Fin p.graph.n → Bool) : Nat :=
  if edgeCoefficientPositive kind p mask || (keep && cardinalCoefficientPositive kind p mask) then 2 else 1

def rhsWidth (kind : Kind) (p : Instance) (keep : Bool) (mask : Fin p.graph.n → Bool) : Nat :=
  max (if edgeRHSPositive kind p mask then 2 else 1)
    (if keep then SignedWidths.width (shiftedBound kind p mask) else 1)

theorem rows_members (kind : Kind) (p : Instance) (keep : Bool) (mask : Fin p.graph.n → Bool)
    (r : BinaryILP.Row p.graph.n) :
    r∈(emitted kind p keep mask).rows ↔
      (∃ e∈conflicts kind p, switchedRow (edgeRow kind e) mask=r) ∨
      (keep=true ∧ switchedRow (cardinalRow kind p) mask=r) := by
  change r∈(rows kind p keep).map (fun r => switchedRow r mask) ↔ _
  cases keep <;>
    simp [rows,edgeRows,List.mem_map,or_and_right,exists_or,exists_and_left]
  exact or_congr Iff.rfl eq_comm

theorem coefficient_small (kind : Kind) (p : Instance) (keep : Bool) (mask : Fin p.graph.n → Bool)
    (z : Int) (member : z∈BinaryILP.coefficientData p.graph.n (emitted kind p keep mask).rows) :
    z= -1 ∨ z=0 ∨ z=1 := by
  obtain ⟨r,inRows,i,equal⟩ := (BinaryILP.coefficient_member _ z).mp member
  have sub := (SubsetILPBounds.row_sublist kind p keep).map (fun r => switchedRow r mask)
  apply SubsetSwitch.switched_small kind p mask z
  exact (BinaryILP.coefficient_member _ z).mpr ⟨r,sub.subset inRows,i,equal⟩

theorem edge_coefficient_one (kind : Kind) {n : Nat} (e : Fin n × Fin n)
    (mask : Fin n → Bool) (i : Fin n) :
    (switchedRow (edgeRow kind e) mask).coefficient i=1 ↔
      (i=e.1 ∨ i=e.2) ∧ (if isCover kind then mask i=true else mask i=false) := by
  by_cases endpoint : i=e.1 ∨ i=e.2 <;>
    cases mode : isCover kind <;> cases value : mask i <;>
      simp [switchedRow,switchedCoefficient,edgeRow,IntegerSums.pairCoeff,sign,endpoint,mode,value]

theorem cardinal_coefficient_one (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool)
    (i : Fin p.graph.n) :
    (switchedRow (cardinalRow kind p) mask).coefficient i=1 ↔
      (if isCover kind then !(mask i) else mask i)=true := by
  cases mode : isCover kind <;> cases value : mask i <;>
    simp [switchedRow,switchedCoefficient,cardinalRow,mode,value]

theorem coefficient_positive (kind : Kind) (p : Instance) (keep : Bool) (mask : Fin p.graph.n → Bool) :
    (1 : Int)∈BinaryILP.coefficientData p.graph.n (emitted kind p keep mask).rows ↔
      (edgeCoefficientPositive kind p mask || (keep && cardinalCoefficientPositive kind p mask))=true := by
  refine (BinaryILP.coefficient_member (n:=p.graph.n) (emitted kind p keep mask).rows (1 : Int)).trans ?_
  simp only [Bool.or_eq_true,Bool.and_eq_true,edgeCoefficientPositive,cardinalCoefficientPositive,List.any_eq_true]
  constructor
  · rintro ⟨r,inRows,i,one⟩
    rcases (rows_members kind p keep mask r).mp inRows with ⟨e,member,equal⟩ | ⟨active,equal⟩
    · subst r
      obtain ⟨endpoint,value⟩ := (edge_coefficient_one kind e mask i).mp one
      apply Or.inl
      refine ⟨e,member,?_⟩
      rcases endpoint with first | last
      · subst i
        cases mode : isCover kind <;> simpa [mode] using Or.inl value
      · subst i
        cases mode : isCover kind <;> simpa [mode] using Or.inr value
    · subst r
      exact Or.inr ⟨active,⟨i,List.mem_finRange i,(cardinal_coefficient_one kind p mask i).mp one⟩⟩
  · rintro (⟨e,member,value⟩ | ⟨active,i,_,value⟩)
    · have endpoint : (if isCover kind then mask e.1=true else mask e.1=false) ∨
          (if isCover kind then mask e.2=true else mask e.2=false) := by
        cases mode : isCover kind <;> simpa [mode] using value
      refine ⟨switchedRow (edgeRow kind e) mask,
        (rows_members kind p keep mask _).mpr (Or.inl ⟨e,member,rfl⟩),?_⟩
      rcases endpoint with first | last
      · exact ⟨e.1,(edge_coefficient_one kind e mask e.1).mpr ⟨Or.inl rfl,first⟩⟩
      · exact ⟨e.2,(edge_coefficient_one kind e mask e.2).mpr ⟨Or.inr rfl,last⟩⟩
    · exact ⟨switchedRow (cardinalRow kind p) mask,
        (rows_members kind p keep mask _).mpr (Or.inr ⟨active,rfl⟩),i,
        (cardinal_coefficient_one kind p mask i).mpr value⟩

theorem coefficient_bits (kind : Kind) (p : Instance) (keep : Bool) (mask : Fin p.graph.n → Bool) :
    (emitted kind p keep mask).coefficientBits=coefficientWidth kind p keep mask := by
  change SignedWidths.fieldWidth (BinaryILP.coefficientData p.graph.n (emitted kind p keep mask).rows)=_
  rw [SignedWidths.field_ternary _ (coefficient_small kind p keep mask)]
  simp only [coefficient_positive kind p keep mask,coefficientWidth]

theorem edge_rhs_one (kind : Kind) (p : Instance) (e : Fin p.graph.n × Fin p.graph.n)
    (member : e∈conflicts kind p) (mask : Fin p.graph.n → Bool) :
    (switchedRow (edgeRow kind e) mask).rhs=1 ↔
      (if isCover kind then mask e.1 && mask e.2 else !(mask e.1) && !(mask e.2))=true := by
  rw [SubsetSwitch.edge_rhs kind p e member mask]
  cases mode : isCover kind <;> cases first : mask e.1 <;> cases last : mask e.2 <;>
    simp [sign,mode,IntegerSums.bit,first,last]

theorem edge_rhs_small (kind : Kind) (p : Instance) (e : Fin p.graph.n × Fin p.graph.n)
    (member : e∈conflicts kind p) (mask : Fin p.graph.n → Bool) :
    (switchedRow (edgeRow kind e) mask).rhs= -1 ∨
      (switchedRow (edgeRow kind e) mask).rhs=0 ∨ (switchedRow (edgeRow kind e) mask).rhs=1 := by
  rw [SubsetSwitch.edge_rhs kind p e member mask]
  cases mode : isCover kind <;> cases first : mask e.1 <;> cases last : mask e.2 <;>
    simp [sign,mode,IntegerSums.bit,first,last]

theorem edge_rhs_field (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) :
    SignedWidths.fieldWidth ((conflicts kind p).map (fun e => (switchedRow (edgeRow kind e) mask).rhs))=
      if edgeRHSPositive kind p mask then 2 else 1 := by
  rw [SignedWidths.field_ternary _ (by
    intro z member
    obtain ⟨e,inEdges,equal⟩ := List.mem_map.mp member
    exact equal ▸ edge_rhs_small kind p e inEdges mask)]
  have one : ((1 : Int)∈(conflicts kind p).map (fun e => (switchedRow (edgeRow kind e) mask).rhs)) ↔
      edgeRHSPositive kind p mask=true := by
    simp only [List.mem_map,edgeRHSPositive,List.any_eq_true]
    exact exists_congr (fun e => and_congr_right (fun member => edge_rhs_one kind p e member mask))
  simp only [one]

theorem rhs_bits (kind : Kind) (p : Instance) (keep : Bool) (mask : Fin p.graph.n → Bool) :
    (emitted kind p keep mask).rhsBits=rhsWidth kind p keep mask := by
  have data : BinaryILP.rhsData (emitted kind p keep mask).rows=
      (conflicts kind p).map (fun e => (switchedRow (edgeRow kind e) mask).rhs)++
        if keep then [shiftedBound kind p mask] else [] := by
    cases keep <;>
      simp [emitted,BooleanSwitch.output,rowOutput,rows,edgeRows,BinaryILP.pack,BinaryILP.rhsData,
        List.map_map,SubsetSwitch.cardinal_rhs,shiftedBound,Function.comp_def]
  change SignedWidths.fieldWidth (BinaryILP.rhsData (emitted kind p keep mask).rows)=_
  rw [data,SignedWidths.field_append,edge_rhs_field]
  cases keep <;> simp [rhsWidth,SignedWidths.fieldWidth,SignedWidths.field_singleton]

def inside (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) : Nat :=
  FiniteRegions.card (conflicts kind p) (fun e => mask e.1 && mask e.2)

def outside (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) : Nat :=
  FiniteRegions.card (conflicts kind p) (fun e => !(mask e.1) && !(mask e.2))

theorem cardinal_positive_iff (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) :
    cardinalCoefficientPositive kind p mask=true ↔
      if isCover kind then card mask<p.graph.n else 0<card mask := by
  cases mode : isCover kind
  · simp only [cardinalCoefficientPositive,mode,Bool.false_eq_true,ite_false]
    exact FiniteRegions.any_positive (List.finRange p.graph.n) mask
  · simp only [cardinalCoefficientPositive,mode,ite_true]
    simpa only [VertexSubsets.card,List.length_finRange] using FiniteRegions.any_complement (List.finRange p.graph.n) mask

theorem edge_rhs_positive_iff (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) :
    edgeRHSPositive kind p mask=true ↔
      if isCover kind then 0<inside kind p mask else 0<outside kind p mask := by
  cases mode : isCover kind <;>
    simp only [edgeRHSPositive,mode,Bool.false_eq_true,ite_false,ite_true] <;>
    exact FiniteRegions.any_positive _ _

theorem edge_coefficient_positive_iff (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) :
    edgeCoefficientPositive kind p mask=true ↔
      if isCover kind then outside kind p mask<(conflicts kind p).length
      else inside kind p mask<(conflicts kind p).length := by
  cases mode : isCover kind
  · have same : (fun e : Fin p.graph.n × Fin p.graph.n => !(mask e.1) || !(mask e.2))=
        (fun e => !(mask e.1 && mask e.2)) := by
      funext e
      cases mask e.1 <;> cases mask e.2 <;> rfl
    simp only [edgeCoefficientPositive,mode,Bool.false_eq_true,ite_false,same]
    exact FiniteRegions.any_complement _ _
  · have same : (fun e : Fin p.graph.n × Fin p.graph.n => mask e.1 || mask e.2)=
        (fun e => !(!(mask e.1) && !(mask e.2))) := by
      funext e
      cases mask e.1 <;> cases mask e.2 <;> rfl
    simp only [edgeCoefficientPositive,mode,ite_true,same]
    exact FiniteRegions.any_complement _ _

def closedCoefficientWidth (kind : Kind) (p : Instance) (keep : Bool) (t q11 q00 : Nat) : Nat :=
  if (if isCover kind then q00<(conflicts kind p).length else q11<(conflicts kind p).length) ∨
      (keep=true ∧ if isCover kind then t<p.graph.n else 0<t) then 2 else 1

def closedRHSWidth (kind : Kind) (p : Instance) (keep : Bool) (t q11 q00 : Nat) : Nat :=
  max (if (if isCover kind then 0<q11 else 0<q00) then 2 else 1)
    (if keep then SignedWidths.width (if isCover kind then p.bound-(t : Int) else (t : Int)-p.bound) else 1)

theorem closed_coefficient (kind : Kind) (p : Instance) (keep : Bool) (mask : Fin p.graph.n → Bool) :
    (emitted kind p keep mask).coefficientBits=
      closedCoefficientWidth kind p keep (card mask) (inside kind p mask) (outside kind p mask) := by
  rw [coefficient_bits]
  simp only [coefficientWidth,closedCoefficientWidth,Bool.or_eq_true,Bool.and_eq_true,
    edge_coefficient_positive_iff kind p mask,cardinal_positive_iff kind p mask]

theorem closed_rhs (kind : Kind) (p : Instance) (keep : Bool) (mask : Fin p.graph.n → Bool) :
    (emitted kind p keep mask).rhsBits=
      closedRHSWidth kind p keep (card mask) (inside kind p mask) (outside kind p mask) := by
  rw [rhs_bits]
  simp only [rhsWidth,closedRHSWidth,edge_rhs_positive_iff kind p mask,shiftedBound]

end NPFormal.SubsetFieldWidths
