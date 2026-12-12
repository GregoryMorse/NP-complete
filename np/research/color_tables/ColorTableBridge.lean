import NPFormal.CSP.CSPCNF
import NPFormal.FiniteRegions

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ColorTableBridge
open FiniteDomainTables

structure Graph where
  n : Nat
  edges : List (Fin n × Fin n)
  forward : ∀ e ∈ edges, e.1.val < e.2.val
  distinct : edges.Nodup

structure Lists where
  graph : Graph
  domains : Fin graph.n → List Nat
  unique : ∀ i, (domains i).Nodup
  colors : ∀ i x, x ∈ domains i → x < 3

structure Precolored where
  graph : Graph
  fixed : Fin graph.n → Option (Fin 3)

def proper (g : Graph) (w : Fin g.n → Nat) : Prop :=
  ∀ e ∈ g.edges, w e.1 ≠ w e.2

def accepts (p : Lists) (w : Fin p.graph.n → Nat) : Prop :=
  (∀ i, w i ∈ p.domains i) ∧ proper p.graph w

def preAccepts (p : Precolored) (w : Fin p.graph.n → Nat) : Prop :=
  (∀ i, w i < 3 ∧ ∀ c, p.fixed i = some c → w i = c.val) ∧ proper p.graph w

def listsProblem : Problem where
  Instance := Lists
  Witness p := Fin p.graph.n → Nat
  valid := accepts

def precoloredProblem : Problem where
  Instance := Precolored
  Witness p := Fin p.graph.n → Nat
  valid := preAccepts

def allowed : Option (Fin 3) → List Nat
  | none => [0, 1, 2]
  | some c => [c.val]

def preLists (p : Precolored) : Lists where
  graph := p.graph
  domains i := allowed (p.fixed i)
  unique i := by cases p.fixed i <;> simp [allowed]
  colors i x member := by
    change x ∈ allowed (p.fixed i) at member
    cases h : p.fixed i with
    | none => simp [allowed, h] at member; omega
    | some c =>
        have same : x = c.val := by simpa [allowed, h] using member
        exact same ▸ c.isLt

theorem preLists_iff (p : Precolored) (w : Fin p.graph.n → Nat) :
    preAccepts p w ↔ accepts (preLists p) w := by
  refine and_congr ?_ Iff.rfl
  refine forall_congr' (fun i => ?_)
  cases h : p.fixed i with
  | none =>
      simp [preLists, allowed, h]
      omega
  | some c =>
      simp [preLists, allowed, h]
      intro same
      exact same.symm ▸ c.isLt

def rows (left right : List Nat) : List (List Nat) :=
  left.flatMap (fun x => (right.filter (fun y => x != y)).map (fun y => [x, y]))

theorem rows_iff {left right : List Nat} {row : List Nat} :
    row ∈ rows left right ↔ ∃ x ∈ left, ∃ y ∈ right, x ≠ y ∧ row = [x, y] := by
  constructor
  · intro h
    obtain ⟨x, xl, inRows⟩ := List.mem_flatMap.mp h
    obtain ⟨y, inFilter, same⟩ := List.mem_map.mp inRows
    have ⟨yr, ne⟩ := List.mem_filter.mp inFilter
    exact ⟨x, xl, y, yr, by simpa using ne, same.symm⟩
  · rintro ⟨x, xl, y, yr, ne, rfl⟩
    exact List.mem_flatMap.mpr ⟨x, xl,
      List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨yr, by simpa using ne⟩, rfl⟩⟩

theorem pair_iff {left right : List Nat} {x y : Nat} :
    [x, y] ∈ rows left right ↔ x ∈ left ∧ y ∈ right ∧ x ≠ y := by
  rw [rows_iff]
  constructor
  · rintro ⟨a, al, b, br, ne, eq⟩
    simp only [List.cons.injEq, and_true] at eq
    simpa [eq.1, eq.2] using And.intro al (And.intro br ne)
  · rintro ⟨a, b, ne⟩
    exact ⟨x, a, y, b, ne, rfl⟩

theorem rows_nodup {a b : List Nat} (ha : a.Nodup) (hb : b.Nodup) : (rows a b).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact (hb.filter _).map _ (fun y z ne eq => ne (by simpa using eq))
  · apply ha.imp
    intro x y ne sx hxs sy hys same
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hxs
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hys
    exact ne (List.cons.inj same).1

def active (left right : List Nat) : Bool := left.any right.contains

theorem active_iff (left right : List Nat) :
    active left right = true ↔ ∃ x, x ∈ left ∧ x ∈ right := by
  simp [active, List.any_eq_true, List.contains_iff_mem]

def kept (compact : Bool) (p : Lists) : List (Fin p.graph.n × Fin p.graph.n) :=
  if compact then p.graph.edges.filter (fun e => active (p.domains e.1) (p.domains e.2)) else p.graph.edges

def edgeTable (p : Lists) (e : Fin p.graph.n × Fin p.graph.n) : Table p.graph.n :=
  ⟨[e.1, e.2], rows (p.domains e.1) (p.domains e.2)⟩

def output (compact : Bool) (p : Lists) : Instance :=
  ⟨p.graph.n, p.domains, p.unique, (kept compact p).map (edgeTable p)⟩

theorem kept_in_graph {compact : Bool} {p : Lists} {e : Fin p.graph.n × Fin p.graph.n}
    (h : e ∈ kept compact p) : e ∈ p.graph.edges := by
  cases compact
  · exact h
  · exact (List.mem_filter.mp h).1

theorem keeps_overlap {compact : Bool} {p : Lists} {e : Fin p.graph.n × Fin p.graph.n}
    (h : e ∈ p.graph.edges) (overlap : ∃ c, c ∈ p.domains e.1 ∧ c ∈ p.domains e.2) :
    e ∈ kept compact p := by
  cases compact
  · exact h
  · exact List.mem_filter.mpr ⟨h, (active_iff _ _).mpr overlap⟩

theorem normalized (compact : Bool) (p : Lists) : HiddenTableLayout.Normalized (output compact p) := by
  intro table present
  obtain ⟨e, inTape, rfl⟩ := List.mem_map.mp present
  have different : e.1 ≠ e.2 := by
    intro same
    have order := p.graph.forward e (kept_in_graph inTape)
    rw [same] at order
    omega
  have pair : ([e.1, e.2] : List (Fin p.graph.n)).Nodup :=
    List.nodup_cons.mpr ⟨fun h => different (List.mem_singleton.mp h), by simp⟩
  refine ⟨pair, rows_nodup (p.unique _) (p.unique _), ?_⟩
  intro row found
  obtain ⟨x, _, y, _, _, rfl⟩ := rows_iff.mp found
  rfl

theorem binary (compact : Bool) (p : Lists) : TableEndpoints.Binary (output compact p) := by
  intro t found
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp found
  exact Nat.le_refl 2

theorem typed (compact : Bool) (p : Lists) : TableLabels.WellTyped (output compact p) := by
  intro t found row inTable
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp found
  obtain ⟨x, hx, y, hy, _, rfl⟩ := rows_iff.mp inTable
  refine ⟨rfl, ?_⟩
  intro j
  have size : j.val < 2 := j.isLt
  rcases (show j.val = 0 ∨ j.val = 1 by omega) with z | o
  · have eq : j = ⟨0, (by decide : 0 < 2)⟩ := Fin.ext z
    subst j
    exact hx
  · have eq : j = ⟨1, (by decide : 1 < 2)⟩ := Fin.ext o
    subst j
    exact hy

def binaryOutput (compact : Bool) (p : Lists) : CSPCNF.binaryProblem.Instance :=
  ⟨⟨⟨output compact p, normalized compact p⟩, binary compact p⟩, typed compact p⟩

theorem semantics (compact : Bool) (p : Lists) (w : Fin p.graph.n → Nat) :
    accepts p w ↔ FiniteDomainTables.InDomains (output compact p) w ∧
      FiniteDomainTables.InTables (output compact p) w := by
  constructor
  · rintro ⟨domain, edges⟩
    refine ⟨domain, ?_⟩
    intro table found
    obtain ⟨e, included, rfl⟩ := List.mem_map.mp found
    exact pair_iff.mpr ⟨domain e.1, domain e.2, edges e (kept_in_graph included)⟩
  · rintro ⟨domain, tables⟩
    refine ⟨domain, ?_⟩
    intro e found same
    have overlap : ∃ c, c ∈ p.domains e.1 ∧ c ∈ p.domains e.2 :=
      ⟨w e.1, domain e.1, same.symm ▸ domain e.2⟩
    have present : edgeTable p e ∈ (output compact p).tables :=
      List.mem_map.mpr ⟨e, keeps_overlap found overlap, rfl⟩
    exact (pair_iff.mp (tables _ present)).2.2 same

def toBinary (compact : Bool) : ParsimoniousReduction listsProblem CSPCNF.binaryProblem where
  map := binaryOutput compact
  witnesses p := (WitnessEquiv.refl (Fin p.graph.n → Nat)).restrict _ _ (semantics compact p)

def preToLists : ParsimoniousReduction precoloredProblem listsProblem where
  map := preLists
  witnesses p := (WitnessEquiv.refl (Fin p.graph.n → Nat)).restrict _ _ (preLists_iff p)

def preToBinary (compact : Bool) : ParsimoniousReduction precoloredProblem CSPCNF.binaryProblem :=
  preToLists.trans (toBinary compact)

end NPFormal.ColorTableBridge
