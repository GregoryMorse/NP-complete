import NPFormal.BooleanSwitch
import NPFormal.FiniteSelections
import NPFormal.SubsetRowBounds
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true
namespace NPFormal.SubsetSwitch
open SubsetDuality SubsetRows VertexSubsets BooleanSwitch

theorem fits_one (z : Int) : SignedWidths.fits z 1 ↔ -1≤z ∧ z≤0 := by
  change (-1≤z ∧ z<1) ↔ (-1≤z ∧ z≤0)
  omega

theorem cardinal_rhs (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) :
    (switchedRow (cardinalRow kind p) mask).rhs=
      if isCover kind then p.bound-(card mask : Int) else (card mask : Int)-p.bound := by
  have value := IntegerSums.dot_constant (List.finRange p.graph.n)
    (if isCover kind then 1 else -1) mask
  change (cardinalRow kind p).lhs mask=(if isCover kind then 1 else -1)*(card mask : Int) at value
  change (cardinalRow kind p).rhs-(cardinalRow kind p).lhs mask=_
  rw [value]
  cases flag : isCover kind <;> simp [cardinalRow,flag] <;> omega

theorem edge_rhs (kind : Kind) (p : Instance) (e : Fin p.graph.n × Fin p.graph.n)
    (member : e∈conflicts kind p) (mask : Fin p.graph.n → Bool) :
    (switchedRow (edgeRow kind e) mask).rhs=
      sign kind-sign kind*IntegerSums.bit (mask e.1)-sign kind*IntegerSums.bit (mask e.2) := by
  change sign kind-(edgeRow kind e).lhs mask=_
  rw [edge_lhs kind p e member mask]
  omega

theorem edge_one (kind : Kind) (p : Instance) (e : Fin p.graph.n × Fin p.graph.n)
    (member : e∈conflicts kind p) (mask : Fin p.graph.n → Bool) :
    SignedWidths.fits (switchedRow (edgeRow kind e) mask).rhs 1 ↔
      if isCover kind then ¬(mask e.1=true ∧ mask e.2=true)
      else mask e.1=true ∨ mask e.2=true := by
  rw [edge_rhs kind p e member mask,fits_one]
  cases mode : isCover kind <;> cases first : mask e.1 <;> cases last : mask e.2 <;>
    simp [sign,mode,IntegerSums.bit,first,last]

theorem cardinal_one (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) :
    SignedWidths.fits (switchedRow (cardinalRow kind p) mask).rhs 1 ↔
      if isCover kind then p.bound≤(card mask : Int) ∧ (card mask : Int)≤p.bound+1
      else (card mask : Int)≤p.bound ∧ p.bound≤(card mask : Int)+1 := by
  rw [cardinal_rhs,fits_one]
  cases isCover kind <;> simp <;> omega

def oneRHS (p : BinaryILP.Instance) : Prop := ∀ r∈p.rows, SignedWidths.fits r.rhs 1

theorem pack_one (n : Nat) (rows : List (BinaryILP.Row n)) :
    (BinaryILP.pack n rows).rhsBits=1 ↔ oneRHS (BinaryILP.pack n rows) := by
  constructor
  · intro width r member
    have capacity := (BinaryILP.pack n rows).rhsFit r member
    simpa only [width] using capacity
  · intro capacity
    have lower := (BinaryILP.pack n rows).rhsPositive
    have upper : (BinaryILP.pack n rows).rhsBits≤1 := by
      apply SignedWidths.field_minimum _ _ (by decide)
      intro z member
      obtain ⟨r,inRows,equal⟩ := (BinaryILP.rhs_member rows z).mp member
      exact equal ▸ capacity r inRows
    omega

theorem row_fields (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool)
    (P : Int → Prop) : (∀ r∈(BooleanSwitch.output (rowOutput kind p true) mask).rows, P r.rhs) ↔
      (∀ e∈conflicts kind p, P (switchedRow (edgeRow kind e) mask).rhs) ∧
      P (switchedRow (cardinalRow kind p) mask).rhs := by
  unfold BooleanSwitch.output rowOutput rows edgeRows BinaryILP.pack
  dsimp only
  simp only [ite_true,List.map_append,List.map_map,List.map_cons,List.map_nil,List.mem_append,
    List.mem_map,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro all
    constructor
    · intro e member
      exact all _ (Or.inl ⟨e,member,rfl⟩)
    · exact all _ (Or.inr rfl)
  · rintro ⟨edges,cardinal⟩ r member
    rcases member with ⟨e,inEdges,equal⟩ | equal
    · subst r
      exact edges e inEdges
    · subst r
      exact cardinal

theorem row_one (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) :
    oneRHS (BooleanSwitch.output (rowOutput kind p true) mask) ↔
      (∀ e∈conflicts kind p, if isCover kind then ¬(mask e.1=true ∧ mask e.2=true)
        else mask e.1=true ∨ mask e.2=true) ∧
      (if isCover kind then p.bound≤(card mask : Int) ∧ (card mask : Int)≤p.bound+1
        else (card mask : Int)≤p.bound ∧ p.bound≤(card mask : Int)+1) := by
  change (∀ r∈(BooleanSwitch.output (rowOutput kind p true) mask).rows,
    SignedWidths.fits r.rhs 1) ↔ _
  rw [row_fields kind p mask (fun z => SignedWidths.fits z 1),cardinal_one kind p mask]
  constructor
  · rintro ⟨edges,cardinal⟩
    exact ⟨fun e member => (edge_one kind p e member mask).mp (edges e member),cardinal⟩
  · rintro ⟨edges,cardinal⟩
    exact ⟨fun e member => (edge_one kind p e member mask).mpr (edges e member),cardinal⟩

theorem graph_one (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) :
    oneRHS (BooleanSwitch.output (rowOutput kind p true) mask) ↔
      (if isCover kind then independent (conflictGraph kind p.graph) mask
        else cover (conflictGraph kind p.graph) mask) ∧
      (if isCover kind then p.bound≤(card mask : Int) ∧ (card mask : Int)≤p.bound+1
        else (card mask : Int)≤p.bound ∧ p.bound≤(card mask : Int)+1) := by
  rw [row_one]
  apply and_congr _ Iff.rfl
  cases flag : isCover kind
  · exact UnorderedConstraints.forall_edges _ (conflictGraph kind p.graph).symmetric
      (fun u v => mask u=true ∨ mask v=true) (fun _ _ => or_comm)
  · exact UnorderedConstraints.forall_edges _ (conflictGraph kind p.graph).symmetric
      (fun u v => ¬(mask u=true ∧ mask v=true)) (fun _ _ => not_congr and_comm)

theorem width_character (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool) :
    (BooleanSwitch.output (rowOutput kind p true) mask).rhsBits=1 ↔
      (if isCover kind then independent (conflictGraph kind p.graph) mask
        else cover (conflictGraph kind p.graph) mask) ∧
      (if isCover kind then p.bound≤(card mask : Int) ∧ (card mask : Int)≤p.bound+1
        else (card mask : Int)≤p.bound ∧ p.bound≤(card mask : Int)+1) :=
  (pack_one p.graph.n _).trans (graph_one kind p mask)

theorem exists_one (kind : Kind) (p : Instance) (k : Nat) (bound : p.bound=(k : Int))
    (upper : k≤p.graph.n) :
    (∃ mask : Fin p.graph.n → Bool, (BooleanSwitch.output (rowOutput kind p true) mask).rhsBits=1) ↔
      (if isCover kind then
        ∃ w : Fin p.graph.n → Bool, independent (conflictGraph kind p.graph) w ∧ card w=k
      else ∃ w : Fin p.graph.n → Bool, cover (conflictGraph kind p.graph) w ∧ card w=k) := by
  constructor
  · rintro ⟨mask,width⟩
    have facts := (width_character kind p mask).mp width
    cases flag : isCover kind
    · have selected : cover (conflictGraph kind p.graph) mask ∧
          (card mask : Int)≤p.bound ∧ p.bound≤(card mask : Int)+1 := by simpa [flag] using facts
      have lower : card mask≤k := by have h := selected.2.1; rw [bound] at h; omega
      simp only [flag,Bool.false_eq_true,ite_false]
      exact ⟨FiniteSelections.extend mask k,
        FiniteSelections.cover_extend (conflictGraph kind p.graph) mask k selected.1,
        FiniteSelections.extend_card mask k lower upper⟩
    · have selected : independent (conflictGraph kind p.graph) mask ∧
          p.bound≤(card mask : Int) ∧ (card mask : Int)≤p.bound+1 := by simpa [flag] using facts
      have enough : k≤card mask := by have h := selected.2.1; rw [bound] at h; omega
      simp only [flag,ite_true]
      exact ⟨FiniteSelections.shrink p.graph.n mask k,
        FiniteSelections.independent_shrink (conflictGraph kind p.graph) mask k selected.1,
        FiniteSelections.shrink_card p.graph.n mask k enough⟩
  · intro solution
    cases flag : isCover kind
    · have selected : ∃ w : Fin p.graph.n → Bool,
          cover (conflictGraph kind p.graph) w ∧ card w=k := by simpa [flag] using solution
      obtain ⟨mask,valid,count⟩ := selected
      refine ⟨mask,(width_character kind p mask).mpr ?_⟩
      have inequality : (k : Int)≤(k : Int)+1 := by omega
      simpa [flag,bound,count] using And.intro valid inequality
    · have selected : ∃ w : Fin p.graph.n → Bool,
          independent (conflictGraph kind p.graph) w ∧ card w=k := by simpa [flag] using solution
      obtain ⟨mask,valid,count⟩ := selected
      refine ⟨mask,(width_character kind p mask).mpr ?_⟩
      have inequality : (k : Int)≤(k : Int)+1 := by omega
      simpa [flag,bound,count] using And.intro valid inequality

theorem balanced_rhs (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool)
    (balanced : p.bound=(card mask : Int)) :
    (BooleanSwitch.output (rowOutput kind p true) mask).rhsBits≤2 := by
  have allowed : ∀ r∈(BooleanSwitch.output (rowOutput kind p true) mask).rows,
      SignedWidths.fits r.rhs 2 := by
    apply (row_fields kind p mask (fun z => SignedWidths.fits z 2)).mpr
    constructor
    · intro e member
      rw [edge_rhs kind p e member mask]
      cases mode : isCover kind <;> cases first : mask e.1 <;> cases last : mask e.2 <;>
        simp [SignedWidths.fits,sign,mode,IntegerSums.bit,first,last]
    · rw [cardinal_rhs,balanced]
      cases isCover kind <;> simp [SignedWidths.fits]
  apply SignedWidths.field_minimum _ _ (by decide)
  intro z member
  obtain ⟨r,inRows,equal⟩ := (BinaryILP.rhs_member _ z).mp member
  exact equal ▸ allowed r inRows

theorem prefix_rhs (kind : Kind) (p : Instance) (k : Nat) (bound : p.bound=(k : Int))
    (upper : k≤p.graph.n) :
    (BooleanSwitch.output (rowOutput kind p true)
      (FiniteSelections.ofSize p.graph.n k)).rhsBits≤2 := by
  apply balanced_rhs
  rw [FiniteSelections.ofSize_card _ _ upper]
  exact bound

theorem no_one_lower (kind : Kind) (p : Instance) (k : Nat) (bound : p.bound=(k : Int))
    (upper : k≤p.graph.n)
    (absent : ¬(if isCover kind then
      ∃ w : Fin p.graph.n → Bool, independent (conflictGraph kind p.graph) w ∧ card w=k
    else ∃ w : Fin p.graph.n → Bool, cover (conflictGraph kind p.graph) w ∧ card w=k))
    (mask : Fin p.graph.n → Bool) :
    2≤(BooleanSwitch.output (rowOutput kind p true) mask).rhsBits := by
  have positive := (BooleanSwitch.output (rowOutput kind p true) mask).rhsPositive
  have different : (BooleanSwitch.output (rowOutput kind p true) mask).rhsBits≠1 :=
    fun equal => absent ((exists_one kind p k bound upper).mp ⟨mask,equal⟩)
  omega

theorem switched_small (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool)
    (z : Int) (member : z∈BinaryILP.coefficientData p.graph.n
      (BooleanSwitch.output (rowOutput kind p true) mask).rows) :
    z= -1 ∨ z=0 ∨ z=1 := by
  obtain ⟨r,inRows,i,equal⟩ := (BinaryILP.coefficient_member _ z).mp member
  change r∈(rows kind p true).map (fun r => switchedRow r mask) at inRows
  obtain ⟨old,inOld,same⟩ := List.mem_map.mp inRows
  cases same
  have original := SubsetRowBounds.coefficient_small kind p true (old.coefficient i)
    ((BinaryILP.coefficient_member _ _).mpr ⟨old,inOld,i,rfl⟩)
  change (if mask i then -old.coefficient i else old.coefficient i)=z at equal
  cases flag : mask i <;> simp [flag] at equal <;> rcases original with h | h | h <;> omega

theorem switched_one (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool)
    (e : Fin p.graph.n × Fin p.graph.n) (member : e∈conflicts kind p) :
    (1 : Int)∈BinaryILP.coefficientData p.graph.n
      (BooleanSwitch.output (rowOutput kind p true) mask).rows := by
  have pair : (switchedRow (cardinalRow kind p) mask).coefficient e.1=1 ∨
      (switchedRow (edgeRow kind e) mask).coefficient e.1=1 := by
    cases mode : isCover kind <;> cases value : mask e.1 <;>
      simp [switchedRow,switchedCoefficient,cardinalRow,edgeRow,sign,
        IntegerSums.pairCoeff,mode,value]
  have cardinal : cardinalRow kind p∈rows kind p true := by simp [rows]
  have edge : edgeRow kind e∈rows kind p true := by
    apply List.mem_append.mpr
    exact Or.inl (List.mem_map.mpr ⟨e,member,rfl⟩)
  have lift : ∀ r∈rows kind p true, switchedRow r mask∈
      (BooleanSwitch.output (rowOutput kind p true) mask).rows := by
    intro r inRows
    exact List.mem_map.mpr ⟨r,inRows,rfl⟩
  apply (BinaryILP.coefficient_member _ 1).mpr
  rcases pair with first | last
  · exact ⟨switchedRow (cardinalRow kind p) mask,lift _ cardinal,e.1,first⟩
  · exact ⟨switchedRow (edgeRow kind e) mask,lift _ edge,e.1,last⟩

theorem coefficient_two (kind : Kind) (p : Instance) (mask : Fin p.graph.n → Bool)
    (e : Fin p.graph.n × Fin p.graph.n) (member : e∈conflicts kind p) :
    (BooleanSwitch.output (rowOutput kind p true) mask).coefficientBits=2 := by
  change SignedWidths.fieldWidth (BinaryILP.coefficientData p.graph.n
    (BooleanSwitch.output (rowOutput kind p true) mask).rows)=2
  rw [SignedWidths.field_ternary _ (switched_small kind p mask)]
  exact ite_eq_left (switched_one kind p mask e member)

theorem one_optimal (kind : Kind) (p : Instance) (a b : Fin p.graph.n → Bool)
    (e : Fin p.graph.n × Fin p.graph.n) (member : e∈conflicts kind p)
    (one : (BooleanSwitch.output (rowOutput kind p true) a).rhsBits=1) :
    ILPCosts.Below (BooleanSwitch.output (rowOutput kind p true) a)
      (BooleanSwitch.output (rowOutput kind p true) b) := by
  apply BooleanSwitch.cost_dominance
  · rw [coefficient_two kind p a e member,coefficient_two kind p b e member]
    exact Nat.le_refl 2
  · have positive := (BooleanSwitch.output (rowOutput kind p true) b).rhsPositive
    omega

theorem no_one_optimal (kind : Kind) (p : Instance) (k : Nat) (bound : p.bound=(k : Int))
    (upper : k≤p.graph.n)
    (e : Fin p.graph.n × Fin p.graph.n) (member : e∈conflicts kind p)
    (absent : ¬(if isCover kind then
      ∃ w : Fin p.graph.n → Bool, independent (conflictGraph kind p.graph) w ∧ card w=k
    else ∃ w : Fin p.graph.n → Bool, cover (conflictGraph kind p.graph) w ∧ card w=k))
    (mask : Fin p.graph.n → Bool) :
    ILPCosts.Below (BooleanSwitch.output (rowOutput kind p true)
      (FiniteSelections.ofSize p.graph.n k))
      (BooleanSwitch.output (rowOutput kind p true) mask) := by
  apply BooleanSwitch.cost_dominance
  · rw [coefficient_two kind p _ e member,coefficient_two kind p mask e member]
    exact Nat.le_refl 2
  · exact Nat.le_trans (prefix_rhs kind p k bound upper)
      (no_one_lower kind p k bound upper absent mask)

end NPFormal.SubsetSwitch

