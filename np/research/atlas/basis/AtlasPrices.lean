import AtlasCNF

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasCNF
open AtlasBasis LocalTupleClauses

variable {n : Nat}

theorem between {p : CNF} {other : List (Row p.n)} (c : Competes p other) :
    Justifies sub (rows p) other ∧ Justifies sub other (rows p) := by
  obtain ⟨keep, covers, _⟩ := computed laws (clauses p)
  constructor
  · intro y hy
    obtain ⟨z,hz,zy⟩ := c.sound y hy
    obtain ⟨x,hx,xz⟩ := covers z hz
    exact ⟨x,hx,laws.trans xz zy⟩
  · exact fun x hx => c.complete x (keep hx)

theorem false_branch (xs ys : List (Row n)) (link : Justifies sub xs ys)
    (zero : [] ∈ ys) : [] ∈ xs := by
  obtain ⟨x,hx,h⟩ := link [] zero
  have empty : x = [] := by
    cases x with
    | nil => rfl
    | cons l _ => exact False.elim (List.not_mem_nil ((sub_iff _ _).mp h (List.mem_cons_self (a := l))))
  exact empty ▸ hx

theorem true_branch (xs ys : List (Row n)) (link : Justifies sub xs ys)
    (empty : xs = []) : ys = [] := by
  subst xs
  cases ys with
  | nil => rfl
  | cons y ys =>
    obtain ⟨_,h,_⟩ := link y List.mem_cons_self
    contradiction

/-- Count a shared negative wire once per input, regardless of fanout. -/
def negatives (rs : List (Row n)) : List (Fin n) :=
  (List.finRange n).filter (fun i => rs.any (fun r => r.any (fun l => decide (l = ⟨i,false⟩))))

theorem negative_mem (rs : List (Row n)) (i : Fin n) :
    i ∈ negatives rs ↔ ∃ r ∈ rs, (⟨i,false⟩ : Literal n) ∈ r := by
  simp [negatives, List.any_eq_true]

theorem shared_minimum (p : CNF) (other : List (Row p.n)) (c : Competes p other) :
    (negatives (rows p)).length ≤ (negatives other).length := by
  have noDup : (negatives (rows p)).Nodup := (List.nodup_finRange p.n).filter _
  apply noDup.length_le_of_subset
  intro i hi
  obtain ⟨x,hx,present⟩ := (negative_mem _ _).mp hi
  obtain ⟨y,hy,yx⟩ := (between c).2 x hx
  obtain ⟨z,hz,zy⟩ := (between c).1 y hy
  have same := distinct (computed laws (clauses p)).2.2 hz hx (laws.trans zy yx)
  subst z
  exact (negative_mem _ _).mpr ⟨y, hy, (sub_iff _ _).mp zy present⟩

def gateCount (rs : List (Row n)) : Nat :=
  if [] ∈ rs then 0 else (negatives rs).length +
    cost (fun k => if k ≥ 2 then 1 else 0) rs + (if rs.length ≥ 2 then 1 else 0)

def wireCount (rs : List (Row n)) : Nat :=
  if [] ∈ rs then 0 else (negatives rs).length +
    cost (fun k => if k ≥ 2 then k else 0) rs + (if rs.length ≥ 2 then rs.length else 0)

def quboBits (rs : List (Row n)) : Nat := n + cost (fun k => k - 2) rs

def partitionVertices (rs : List (Row n)) : Nat :=
  if [] ∈ rs then 0 else if rs = [] then 2*n else
    3 + n + (negatives rs).length + 4 * cost (fun k => k - 1) rs

/-- The gate and wire layouts use a single final AND only for two or
    more surviving clauses. The partition layout uses matching for a free cube. -/
theorem frontend_minima (p : CNF) (other : List (Row p.n)) (c : Competes p other) :
    gateCount (rows p) ≤ gateCount other ∧ wireCount (rows p) ≤ wireCount other ∧
    quboBits (rows p) ≤ quboBits other ∧ partitionVertices (rows p) ≤ partitionVertices other := by
  have bits := minimum_cost p other c (fun k => k-2) (by intros; omega)
  have no := between c
  have reject : [] ∈ rows p ↔ [] ∈ other :=
    ⟨false_branch _ _ no.2, false_branch _ _ no.1⟩
  have free : rows p = [] ↔ other = [] := ⟨true_branch _ _ no.1, true_branch _ _ no.2⟩
  have shared := shared_minimum p other c
  have arity := length_minimum p other c
  have gates := minimum_cost p other c (fun k => if k ≥ 2 then 1 else 0) (by intros; split <;> split <;> omega)
  have wires := minimum_cost p other c (fun k => if k ≥ 2 then k else 0) (by intros; split <;> split <;> omega)
  have vertices := minimum_cost p other c (fun k => k-1) (by intros; omega)
  simp only [gateCount, wireCount, quboBits, partitionVertices, reject, free]
  split
  · exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.add_le_add_left bits _,Nat.le_refl _⟩
  · refine ⟨?_,?_,Nat.add_le_add_left bits _,?_⟩
    · split <;> split <;> omega
    · split <;> split <;> omega
    · split <;> omega

end NPFormal.AtlasCNF
