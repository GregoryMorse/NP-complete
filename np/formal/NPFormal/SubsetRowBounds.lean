import NPFormal.SubsetRows
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.SubsetRowBounds
open SubsetDuality SubsetRows GraphComplements

def q (kind : Kind) (p : Instance) := (conflicts kind p).length
def active (keep : Bool) : Nat := if keep then 1 else 0

theorem conflict_count (kind : Kind) (p : Instance) :
    q kind p=if isClique kind then p.graph.n*(p.graph.n-1)/2-edgeCount p.graph else edgeCount p.graph := by
  change edgeCount (toggleGraph (isClique kind) p.graph)=_
  cases isClique kind
  · rfl
  · exact edge_count p.graph

theorem edge_nonzeros (kind : Kind) (p : Instance) (e : Fin p.graph.n × Fin p.graph.n)
    (member : e∈conflicts kind p) : BinaryILP.rowNonzeros (edgeRow kind e)=2 := by
  have ordered := (UnorderedConstraints.mem_edges (conflictGraph kind p.graph).adjacent e.1 e.2).mp member
  have different : e.1≠e.2 := by intro same; have values := congrArg Fin.val same; omega
  have nonzero : sign kind≠0 := by cases flag : isCover kind <;> simp [sign,flag]
  exact IntegerSums.pair_support (List.finRange p.graph.n) (List.nodup_finRange _) e.1 e.2 different
    (List.mem_finRange _) (List.mem_finRange _) (sign kind) nonzero

theorem cardinal_nonzeros (kind : Kind) (p : Instance) :
    BinaryILP.rowNonzeros (cardinalRow kind p)=p.graph.n := by
  have all : ∀ i∈List.finRange p.graph.n, decide ((cardinalRow kind p).coefficient i≠0)=true := by
    intro i _
    cases flag : isCover kind <;> simp [cardinalRow,flag]
  exact (congrArg List.length (List.filter_eq_self.mpr all)).trans List.length_finRange

theorem row_count (kind : Kind) (p : Instance) (keep : Bool) :
    (rowOutput kind p keep).rows.length=q kind p+active keep := by
  cases keep <;> simp [rowOutput,BinaryILP.pack,rows,edgeRows,q,active]

theorem edge_sum (kind : Kind) (p : Instance) :
    ((edgeRows kind p).map BinaryILP.rowNonzeros).sum=2*q kind p := by
  have each : (conflicts kind p).map (fun e => BinaryILP.rowNonzeros (edgeRow kind e))=
      (conflicts kind p).map (fun _ => 2) :=
    List.map_congr_left (fun e member => edge_nonzeros kind p e member)
  simp only [edgeRows,List.map_map,Function.comp_def]
  rw [each]
  simp [List.map_const',List.sum_replicate_nat,q,Nat.mul_comm]

theorem row_nonzeros (kind : Kind) (p : Instance) (keep : Bool) :
    BinaryILP.nonzeros (rowOutput kind p keep)=2*q kind p+active keep*p.graph.n := by
  cases keep
  · change ((edgeRows kind p++[]).map BinaryILP.rowNonzeros).sum=_
    simp [edge_sum,active]
  · change ((edgeRows kind p++[cardinalRow kind p]).map BinaryILP.rowNonzeros).sum=_
    simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      edge_sum,cardinal_nonzeros,active,ite_true,Nat.one_mul,Nat.add_zero]

theorem rhs_data (kind : Kind) (p : Instance) (keep : Bool) :
    BinaryILP.rhsData (rows kind p keep)=List.replicate (q kind p) (sign kind)++
      if keep then [(cardinalRow kind p).rhs] else [] := by
  cases keep <;> simp [rows,BinaryILP.rhsData,edgeRows,edgeRow,q,List.map_const',Function.comp_def]

def rhsWidth (kind : Kind) (p : Instance) (keep : Bool) : Nat :=
  max (if isCover kind=false ∧ 0<q kind p then 2 else 1)
    (if keep then SignedWidths.width (cardinalRow kind p).rhs else 1)

theorem rhs_bits (kind : Kind) (p : Instance) (keep : Bool) :
    (rowOutput kind p keep).rhsBits=rhsWidth kind p keep := by
  change SignedWidths.fieldWidth (BinaryILP.rhsData (rows kind p keep))=_
  rw [rhs_data,SignedWidths.field_append,SignedWidths.field_replicate]
  have alphabet : (if q kind p=0 then 1 else SignedWidths.width (sign kind))=
      if isCover kind=false ∧ 0<q kind p then 2 else 1 := by
    cases flag : isCover kind
    · by_cases zero : q kind p=0
      · simp [flag,zero,sign]
      · have positive : 0<q kind p := by omega
        simp [flag,zero,positive,sign,SignedWidths.one_width]
    · simp [flag,sign,SignedWidths.minus_one_width]
  rw [alphabet]
  cases keep <;> simp [rhsWidth,SignedWidths.fieldWidth,SignedWidths.field_singleton]

theorem coefficient_small (kind : Kind) (p : Instance) (keep : Bool) (z : Int)
    (member : z∈BinaryILP.coefficientData p.graph.n (rows kind p keep)) : z= -1 ∨ z=0 ∨ z=1 := by
  obtain ⟨r,row,i,equal⟩ := (BinaryILP.coefficient_member (rows kind p keep) z).mp member
  change r∈edgeRows kind p++(if keep then [cardinalRow kind p] else []) at row
  rcases List.mem_append.mp row with edge | cardinal
  · obtain ⟨e,_,same⟩ := List.mem_map.mp edge
    cases same
    change IntegerSums.pairCoeff e.1 e.2 (sign kind) i=z at equal
    unfold IntegerSums.pairCoeff sign at equal
    split at equal
    · cases flag : isCover kind <;> simp [flag] at equal <;> simp [←equal]
    · exact Or.inr (Or.inl equal.symm)
  · cases flag : keep
    · simp [flag] at cardinal
    · have same : r=cardinalRow kind p := by simpa [flag] using cardinal
      subst r
      change (if isCover kind then 1 else -1)=z at equal
      cases mode : isCover kind <;> simp [mode] at equal <;> simp [←equal]

def coefficientWidth (kind : Kind) (p : Instance) (keep : Bool) : Nat :=
  if (isCover kind=true ∧ keep=true ∧ 0<p.graph.n) ∨ (isCover kind=false ∧ 0<q kind p) then 2 else 1

theorem coefficient_one (kind : Kind) (p : Instance) (keep : Bool) :
    (1 : Int)∈BinaryILP.coefficientData p.graph.n (rows kind p keep) ↔
      (isCover kind=true ∧ keep=true ∧ 0<p.graph.n) ∨ (isCover kind=false ∧ 0<q kind p) := by
  constructor
  · intro present
    obtain ⟨r,row,i,one⟩ := (BinaryILP.coefficient_member (rows kind p keep) 1).mp present
    change r∈edgeRows kind p++(if keep then [cardinalRow kind p] else []) at row
    rcases List.mem_append.mp row with edge | cardinal
    · obtain ⟨e,inEdges,same⟩ := List.mem_map.mp edge
      cases same
      have noncover : isCover kind=false := by
        cases flag : isCover kind
        · rfl
        · by_cases selected : i=e.1 ∨ i=e.2 <;>
            simp [edgeRow,IntegerSums.pairCoeff,sign,flag,selected] at one
      exact Or.inr ⟨noncover,List.length_pos_of_mem inEdges⟩
    · have kept : keep=true := by cases flag : keep <;> simp [flag] at cardinal ⊢
      have same : r=cardinalRow kind p := by simpa [kept] using cardinal
      subst r
      have covered : isCover kind=true := by
        cases flag : isCover kind
        · simp [cardinalRow,flag] at one
        · rfl
      exact Or.inl ⟨covered,kept,by have value := i.isLt; omega⟩
  · rintro (⟨covered,kept,positive⟩ | ⟨noncover,positive⟩)
    · apply (BinaryILP.coefficient_member (rows kind p keep) 1).mpr
      refine ⟨cardinalRow kind p,List.mem_append.mpr (Or.inr (by simp [kept])),⟨0,positive⟩,?_⟩
      simp [cardinalRow,covered]
    · obtain ⟨e,inEdges⟩ : ∃ e, e∈conflicts kind p := by
        cases table : conflicts kind p with
        | nil => simp [q,table] at positive
        | cons e es => exact ⟨e,by simp [table]⟩
      apply (BinaryILP.coefficient_member (rows kind p keep) 1).mpr
      refine ⟨edgeRow kind e,List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e,inEdges,rfl⟩)),e.1,?_⟩
      simp [edgeRow,IntegerSums.pairCoeff,sign,noncover]

theorem coefficient_bits (kind : Kind) (p : Instance) (keep : Bool) :
    (rowOutput kind p keep).coefficientBits=coefficientWidth kind p keep := by
  change SignedWidths.fieldWidth (BinaryILP.coefficientData p.graph.n (rows kind p keep))=_
  rw [SignedWidths.field_ternary _ (fun z member => coefficient_small kind p keep z member)]
  simp only [coefficient_one kind p keep,coefficientWidth]

theorem payload_formula (kind : Kind) (p : Instance) (keep : Bool) :
    BinaryILP.payload (rowOutput kind p keep)=
      p.graph.n*(q kind p+active keep)*coefficientWidth kind p keep+
        (q kind p+active keep)*rhsWidth kind p keep := by
  unfold BinaryILP.payload
  rw [row_count,coefficient_bits,rhs_bits]
  rfl

end NPFormal.SubsetRowBounds
