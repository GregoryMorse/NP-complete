import NPFormal.SubsetDuality
import NPFormal.BinaryILP
import NPFormal.UnorderedConstraints
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.SubsetRows
open SubsetDuality VertexSubsets GraphComplements

def conflictGraph (kind : Kind) (g : SymmetricGraphs.Instance) : SymmetricGraphs.Instance := toggleGraph (isClique kind) g
def conflicts (kind : Kind) (p : Instance) : List (Fin p.graph.n × Fin p.graph.n) :=
  FiniteGraphCounts.edges (conflictGraph kind p.graph).adjacent
def sign (kind : Kind) : Int := if isCover kind then -1 else 1

def edgeRow (kind : Kind) {n : Nat} (e : Fin n × Fin n) : BinaryILP.Row n :=
  ⟨IntegerSums.pairCoeff e.1 e.2 (sign kind),sign kind⟩

def edgeRows (kind : Kind) (p : Instance) : List (BinaryILP.Row p.graph.n) :=
  (conflicts kind p).map (edgeRow kind)

def cardinalRow (kind : Kind) (p : Instance) : BinaryILP.Row p.graph.n :=
  ⟨fun _ => if isCover kind then 1 else -1,if isCover kind then p.bound else -p.bound⟩

def rows (kind : Kind) (p : Instance) (keep : Bool) : List (BinaryILP.Row p.graph.n) :=
  edgeRows kind p++if keep then [cardinalRow kind p] else []

def rowOutput (kind : Kind) (p : Instance) (keep : Bool) := BinaryILP.pack p.graph.n (rows kind p keep)

def cardinalCondition (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) : Prop :=
  if isCover kind then (card w : Int)≤p.bound else p.bound≤(card w : Int)

def pairCondition {n : Nat} (kind : Kind) (w : Fin n → Bool) (u v : Fin n) : Prop :=
  if isCover kind then w u=true ∨ w v=true else ¬(w u=true ∧ w v=true)

def edgeCondition (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) : Prop :=
  ∀ e∈conflicts kind p, pairCondition kind w e.1 e.2

theorem edge_lhs (kind : Kind) (p : Instance) (e : Fin p.graph.n × Fin p.graph.n)
    (member : e∈conflicts kind p) (w : Fin p.graph.n → Bool) :
    (edgeRow kind e).lhs w=sign kind*IntegerSums.bit (w e.1)+sign kind*IntegerSums.bit (w e.2) := by
  have ordered := (UnorderedConstraints.mem_edges (conflictGraph kind p.graph).adjacent e.1 e.2).mp member
  have different : e.1≠e.2 := by intro same; have values := congrArg Fin.val same; omega
  exact IntegerSums.dot_pair (List.finRange p.graph.n) (List.nodup_finRange _) e.1 e.2
    different (List.mem_finRange _) (List.mem_finRange _) (sign kind) w

theorem edge_row_semantics (kind : Kind) (p : Instance) (e : Fin p.graph.n × Fin p.graph.n)
    (member : e∈conflicts kind p) (w : Fin p.graph.n → Bool) :
    (edgeRow kind e).lhs w≤(edgeRow kind e).rhs ↔ pairCondition kind w e.1 e.2 := by
  rw [edge_lhs kind p e member w]
  change sign kind*IntegerSums.bit (w e.1)+sign kind*IntegerSums.bit (w e.2)≤sign kind ↔_
  unfold sign pairCondition
  cases isCover kind
  · simpa using IntegerSums.independent_row (w e.1) (w e.2)
  · exact IntegerSums.cover_row (w e.1) (w e.2)

theorem edge_rows_semantics (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) :
    (∀ r∈edgeRows kind p, r.lhs w≤r.rhs) ↔ edgeCondition kind p w := by
  constructor
  · intro valid e member
    exact (edge_row_semantics kind p e member w).mp (valid _ (List.mem_map.mpr ⟨e,member,rfl⟩))
  · intro valid r member
    change r∈(conflicts kind p).map (edgeRow kind) at member
    obtain ⟨e,inEdges,equal⟩ := List.mem_map.mp member
    cases equal
    exact (edge_row_semantics kind p e inEdges w).mpr (valid e inEdges)

theorem cardinal_row_semantics (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) :
    (cardinalRow kind p).lhs w≤(cardinalRow kind p).rhs ↔ cardinalCondition kind p w := by
  have value := IntegerSums.dot_constant (List.finRange p.graph.n)
    (if isCover kind then 1 else -1) w
  change (cardinalRow kind p).lhs w=(if isCover kind then 1 else -1)*(card w : Int) at value
  rw [value]
  unfold cardinalRow cardinalCondition
  cases isCover kind <;> simp <;> omega

theorem edge_condition_graph (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) :
    edgeCondition kind p w ↔ if isCover kind then cover (conflictGraph kind p.graph) w
      else independent (conflictGraph kind p.graph) w := by
  unfold edgeCondition conflicts pairCondition
  cases isCover kind
  · change (∀ e∈FiniteGraphCounts.edges (conflictGraph kind p.graph).adjacent,
        ¬(w e.1=true ∧ w e.2=true)) ↔ independent (conflictGraph kind p.graph) w
    exact UnorderedConstraints.forall_edges _ (conflictGraph kind p.graph).symmetric
      (fun u v => ¬(w u=true ∧ w v=true)) (fun _ _ => not_congr and_comm)
  · change (∀ e∈FiniteGraphCounts.edges (conflictGraph kind p.graph).adjacent,
        w e.1=true ∨ w e.2=true) ↔ cover (conflictGraph kind p.graph) w
    exact UnorderedConstraints.forall_edges _ (conflictGraph kind p.graph).symmetric
      (fun u v => w u=true ∨ w v=true) (fun _ _ => or_comm)

theorem source_characterization (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) :
    valid kind p w ↔ cardinalCondition kind p w ∧ edgeCondition kind p w := by
  rw [edge_condition_graph]
  cases kind
  · rfl
  · rfl
  · change (p.bound≤(card w : Int) ∧ clique p.graph w) ↔
      (p.bound≤(card w : Int) ∧ independent (complement p.graph) w)
    rw [clique_complement_independent]

theorem output_semantics (kind : Kind) (p : Instance) (keep : Bool) (w : Fin p.graph.n → Bool) :
    BinaryILP.accepts (rowOutput kind p keep) w ↔
      edgeCondition kind p w ∧ (keep=true → cardinalCondition kind p w) := by
  rw [BinaryILP.accepts_iff (rowOutput kind p keep) w]
  change (∀ r∈rows kind p keep, r.lhs w≤r.rhs) ↔_
  have separate : (∀ r∈rows kind p keep, r.lhs w≤r.rhs) ↔
      (∀ r∈edgeRows kind p, r.lhs w≤r.rhs) ∧ (keep=true → (cardinalRow kind p).lhs w≤(cardinalRow kind p).rhs) := by
    cases keep
    · simp [rows]
    · constructor
      · intro all
        change ∀ r∈edgeRows kind p++[cardinalRow kind p], r.lhs w≤r.rhs at all
        exact ⟨fun r member => all r (List.mem_append.mpr (Or.inl member)),
          fun _ => all _ (List.mem_append.mpr (Or.inr (by simp)))⟩
      · rintro ⟨edges,cardinal⟩ r member
        change r∈edgeRows kind p++[cardinalRow kind p] at member
        rcases List.mem_append.mp member with earlier | last
        · exact edges r earlier
        · have same := List.mem_singleton.mp last
          subst r
          exact cardinal rfl
  rw [separate,edge_rows_semantics kind p w]
  exact and_congr Iff.rfl (imp_congr_right (fun _ => cardinal_row_semantics kind p w))

def keepCard (kind : Kind) (p : Instance) : Bool :=
  if isCover kind then decide (p.bound<(p.graph.n : Int)) else decide (0<p.bound)

theorem omitted_cardinal (kind : Kind) (p : Instance) (missing : keepCard kind p=false)
    (w : Fin p.graph.n → Bool) : cardinalCondition kind p w := by
  have count := complement_card w
  unfold keepCard at missing
  cases flag : isCover kind <;> simp [flag] at missing <;>
    simp [cardinalCondition,flag] <;> omega

theorem regular_semantics (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) :
    valid kind p w ↔ BinaryILP.accepts (rowOutput kind p (keepCard kind p)) w := by
  rw [source_characterization,output_semantics]
  cases flag : keepCard kind p
  · have card := omitted_cardinal kind p flag w
    simp [card]
  · simpa using (and_comm : (cardinalCondition kind p w ∧ edgeCondition kind p w) ↔
      (edgeCondition kind p w ∧ cardinalCondition kind p w))

theorem raw_semantics (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) :
    valid kind p w ↔ BinaryILP.accepts (rowOutput kind p true) w := by
  rw [source_characterization,output_semantics]
  simpa using (and_comm : (cardinalCondition kind p w ∧ edgeCondition kind p w) ↔
    (edgeCondition kind p w ∧ cardinalCondition kind p w))

end NPFormal.SubsetRows
