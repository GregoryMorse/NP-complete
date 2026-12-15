import AtlasPairs
import ListPrecolorReduction
import RawColorWords

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasColors
open AtlasPairs ColorTableBridge

/-- Compare the allowed pairs at each pair of labels, with their domains
    fixed. Do this before asking for a global coloring. -/
def test {n : Nat} (edges : List (Pair n)) (e : Pair n) (x y : Nat) : Prop :=
  e ∈ edges → x ≠ y

def SameTables (p : Lists) (edges : List (Pair p.graph.n)) : Prop :=
  ∀ e : Pair p.graph.n, e.1.val < e.2.val →
    ∀ x ∈ p.domains e.1, ∀ y ∈ p.domains e.2,
    test edges e x y ↔ test p.graph.edges e x y

def trimGraph (p : Lists) : Graph where
  n := p.graph.n
  edges := kept true p
  forward e h := p.graph.forward e (kept_in_graph h)
  distinct := p.graph.distinct.filter _

theorem tables (p : Lists) : SameTables p (trimGraph p).edges := by
  intro e _ x hx y hy
  constructor
  · intro testKept present eq
    subst y
    exact testKept (keeps_overlap (compact := true) present ⟨x,hx,hy⟩) rfl
  · exact fun old h => old (kept_in_graph (compact := true) h)

theorem minimum (p : Lists) (other : List (Pair p.graph.n)) (ok : SameTables p other) :
    (trimGraph p).edges ⊆ other ∧ (trimGraph p).edges.length ≤ other.length := by
  apply least (trimGraph p).distinct
  intro e he
  obtain ⟨old, active⟩ := List.mem_filter.mp (show e ∈ kept true p from he)
  obtain ⟨x,hx,hy⟩ := (active_iff _ _).mp active
  apply Classical.byContradiction
  intro missing
  exact (ok e (p.graph.forward e old) x hx x hy).mp (fun h => False.elim (missing h)) old rfl

def trim (p : Lists) : Lists := ⟨trimGraph p,p.domains,p.unique,p.colors⟩
def trimFixed (p : Precolored) : Precolored := ⟨trimGraph (preLists p),p.fixed⟩

theorem valid (p : Lists) (w : Fin p.graph.n → Nat) : accepts (trim p) w ↔ accepts p w := by
  constructor
  · rintro ⟨inDomain, proper⟩
    exact ⟨inDomain, fun e he => (tables p e (p.graph.forward e he) _ (inDomain _) _ (inDomain _)).mp
      (fun h => proper e h) he⟩
  · rintro ⟨inDomain, proper⟩
    exact ⟨inDomain, fun e he => proper e (kept_in_graph (compact := true) he)⟩

theorem fixed_valid (p : Precolored) (w : Fin p.graph.n → Nat) :
    preAccepts (trimFixed p) w ↔ preAccepts p w :=
  (preLists_iff (trimFixed p) w).trans ((valid (preLists p) w).trans (preLists_iff p w).symm)

def listMap : ParsimoniousReduction listsProblem listsProblem :=
  ⟨trim, fun p => (WitnessEquiv.refl _).restrict _ _ (fun w => (valid p w).symm)⟩

def fixedMap : ParsimoniousReduction precoloredProblem precoloredProblem :=
  ⟨trimFixed, fun p => (WitnessEquiv.refl _).restrict _ _ (fun w => (fixed_valid p w).symm)⟩

def gm02 := preToLists.trans listMap
def gm03 := ListPrecolorReduction.reduction.trans fixedMap

theorem gm02_minimum (p : Precolored) (other : List (Pair p.graph.n))
    (ok : SameTables (preLists p) other) :
    (gm02.map p).graph.edges.length ≤ other.length :=
  (minimum (preLists p) other ok).2

theorem gm03_minimum (p : Lists)
    (other : List (Pair (ListPrecolorReduction.reduction.map p).graph.n))
    (ok : SameTables (preLists (ListPrecolorReduction.reduction.map p)) other) :
    (gm03.map p).graph.edges.length ≤ other.length :=
  (minimum (preLists (ListPrecolorReduction.reduction.map p)) other ok).2

/-- On raw inclusion color 0 is available everywhere. Testing (0,0)
    alone forces every edge, including in an uncolorable graph. -/
theorem raw_minimum (g : SymmetricGraphs.Instance) (other : List (Pair g.n))
    (ok : ∀ i j : Fin g.n, i.val < j.val → ∀ x : Nat, x < 3 → ∀ y : Nat, y < 3 →
      (test other (i,j) x y ↔ (g.adjacent i j = true → x ≠ y))) :
    (FiniteGraphCounts.edges (RawColorWords.includeThree.map g).graph.adjacent).length ≤ other.length := by
  apply And.right (a := FiniteGraphCounts.edges g.adjacent ⊆ other)
  apply least (distinct g.adjacent)
  rintro ⟨i,j⟩ h
  obtain ⟨lt,edge⟩ := (member g.adjacent i j).mp h
  apply Classical.byContradiction
  intro missing
  exact (ok i j lt 0 (by decide) 0 (by decide)).mp (fun k => False.elim (missing k)) edge rfl

end NPFormal.AtlasColors
