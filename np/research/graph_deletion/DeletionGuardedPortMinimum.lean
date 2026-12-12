import DeletionCoverWidthMinimum
import DeletionPortRaw
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionGuardedPortMinimum
open DeletionFan (Fan)
open DeletionPorts (Direction directions)
open DeletionAsymmetricPorts (Layout costs width)
open DeletionCoverWidthMinimum (leastWidth)

theorem positive {n : Nat} (p : Fan n) (budget : Nat) (i : Fin p.edges.length) :
    1 ≤ leastWidth p budget i := by
  unfold leastWidth
  split
  · omega
  · split <;> omega

def cheapest {n : Nat} (p : Fan n) (budget : Nat) : Layout p where
  direct _ := true
  detours d := leastWidth p budget d.1 - 1

theorem cheapest_width {n : Nat} (p : Fan n) (budget : Nat) (d : Direction p) :
    width (cheapest p budget) d = leastWidth p budget d.1 := by
  have enough := positive p budget d.1
  change 1 + (leastWidth p budget d.1 - 1) = leastWidth p budget d.1
  omega

theorem cheapest_cost {n : Nat} (p : Fan n) (budget : Nat) (i : Fin p.edges.length) :
    (costs (cheapest p budget)).width i = leastWidth p budget i := by
  change min (width (cheapest p budget) (i,false)) (width (cheapest p budget) (i,true)) = _
  simp only [cheapest_width, Nat.min_self]

theorem cheapest_passes {n : Nat} (p : Fan n) (budget : Nat) (nonempty : p.edges ≠ []) :
    DeletionBitmapCoverGuard.check (costs (cheapest p budget)) budget = true := by
  apply (DeletionCoverWidthMinimum.least_widths (costs (cheapest p budget)) budget nonempty).mpr
  intro i
  let j : Fin p.edges.length := i
  exact Nat.le_of_eq (cheapest_cost p budget j).symm

theorem direction_width {n : Nat} {p : Fan n} (l : Layout p) (budget : Nat) (nonempty : p.edges ≠ [])
    (accepted : DeletionBitmapCoverGuard.check (costs l) budget = true) (d : Direction p) :
    leastWidth p budget d.1 ≤ width l d := by
  obtain ⟨i, side⟩ := d
  have bound := (DeletionCoverWidthMinimum.least_widths (costs l) budget nonempty).mp accepted i
  change leastWidth p budget i ≤ min (width l (i,false)) (width l (i,true)) at bound
  cases side
  · exact Nat.le_trans bound (Nat.min_le_left _ _)
  · exact Nat.le_trans bound (Nat.min_le_right _ _)

def directionArcs {n : Nat} {p : Fan n} (l : Layout p) (d : Direction p) : Nat :=
  (l.direct d).toNat + 2 * l.detours d

theorem direction_minima {n : Nat} {p : Fan n} (l : Layout p) (budget : Nat) (nonempty : p.edges ≠ [])
    (accepted : DeletionBitmapCoverGuard.check (costs l) budget = true) (d : Direction p) :
    leastWidth p budget d.1 - 1 ≤ l.detours d ∧
      2 * leastWidth p budget d.1 - 1 ≤ directionArcs l d := by
  have enough := direction_width l budget nonempty accepted d
  cases direct : l.direct d <;> simp [width, directionArcs, direct] at enough ⊢ <;> omega

theorem cheapest_direction_arcs {n : Nat} (p : Fan n) (budget : Nat) (d : Direction p) :
    directionArcs (cheapest p budget) d = 2 * leastWidth p budget d.1 - 1 := by
  have enough := positive p budget d.1
  change 1 + 2 * (leastWidth p budget d.1 - 1) = _
  omega

theorem flatMap_lengths {A B : Type} (items : List A) (emit : A → List B) :
    (items.flatMap emit).length = (items.map (fun x => (emit x).length)).sum := by
  induction items with
  | nil => rfl
  | cons item rest ih => simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

theorem pair_lengths {A B : Type} (items : List A) (left right : A → B) :
    (items.flatMap (fun x => [left x, right x])).length = 2 * items.length := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem direction_arc_length {n : Nat} {p : Fan n} (l : Layout p) (d : Direction p) :
    (DeletionAsymmetricPorts.directArcs l d ++ DeletionAsymmetricPorts.pathArcs l d).length =
      directionArcs l d := by
  have pair : (DeletionAsymmetricPorts.pathArcs l d).length = 2 * l.detours d := by
    rw [DeletionAsymmetricPorts.pathArcs, pair_lengths, List.length_finRange]
  cases has : l.direct d <;> simp [directionArcs, DeletionAsymmetricPorts.directArcs, has, pair] <;> omega

def sizes {n : Nat} {p : Fan n} (l : Layout p) : Nat × Nat :=
  (2*n + ((directions p).map l.detours).sum,
   n + ((directions p).map (directionArcs l)).sum)

theorem vertex_length {n : Nat} {p : Fan n} (l : Layout p) :
    (DeletionPortRaw.vertices l).length = (sizes l).1 := by
  rw [DeletionPortRaw.vertices, List.length_append, pair_lengths, List.length_finRange, flatMap_lengths]
  simp only [sizes, List.length_map, List.length_finRange]

theorem arc_length {n : Nat} {p : Fan n} (l : Layout p) :
    (DeletionPortRaw.arcs l).length = (sizes l).2 := by
  rw [DeletionPortRaw.arcs, List.length_append, List.length_map, List.length_finRange]
  simp only [sizes, DeletionAsymmetricPorts.auxArcs, flatMap_lengths, direction_arc_length]

theorem sum_le_pointwise {A : Type} (items : List A) (a b : A → Nat)
    (bound : ∀ x, a x ≤ b x) : (items.map a).sum ≤ (items.map b).sum := by
  induction items with
  | nil => exact Nat.le_refl 0
  | cons x rest ih => exact Nat.add_le_add (bound x) ih

theorem sizes_minimum {n : Nat} {p : Fan n} (l : Layout p) (budget : Nat) (nonempty : p.edges ≠ [])
    (accepted : DeletionBitmapCoverGuard.check (costs l) budget = true) :
    (sizes (cheapest p budget)).1 ≤ (sizes l).1 ∧ (sizes (cheapest p budget)).2 ≤ (sizes l).2 := by
  have localBound := direction_minima l budget nonempty accepted
  exact ⟨Nat.add_le_add_left (sum_le_pointwise (directions p) _ _ (fun d => (localBound d).1)) (2*n),
    Nat.add_le_add_left (sum_le_pointwise (directions p) _ _ (fun d => by
      rw [cheapest_direction_arcs]
      exact (localBound d).2)) n⟩

theorem emitted_minimum {n : Nat} {p : Fan n} (l : Layout p) (budget : Nat) (nonempty : p.edges ≠ [])
    (accepted : DeletionBitmapCoverGuard.check (costs l) budget = true) :
    (DeletionPortRaw.vertices (cheapest p budget)).length ≤ (DeletionPortRaw.vertices l).length ∧
      (DeletionPortRaw.arcs (cheapest p budget)).length ≤ (DeletionPortRaw.arcs l).length := by
  simp only [vertex_length, arc_length]
  exact sizes_minimum l budget nonempty accepted

theorem direction_sum {n : Nat} (p : Fan n) (f : Fin p.edges.length → Nat) :
    ((directions p).map (fun d => f d.1)).sum = 2 * ((List.finRange p.edges.length).map f).sum := by
  unfold directions
  induction List.finRange p.edges.length with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.sum_cons, ih]
    omega

theorem cheapest_sizes {n : Nat} (p : Fan n) (budget : Nat) :
    sizes (cheapest p budget) =
      (2*n + 2 * ((List.finRange p.edges.length).map (fun i => leastWidth p budget i - 1)).sum,
       n + 2 * ((List.finRange p.edges.length).map (fun i => 2 * leastWidth p budget i - 1)).sum) := by
  have arcs : directionArcs (cheapest p budget) =
      fun d => 2 * leastWidth p budget d.1 - 1 := funext (cheapest_direction_arcs p budget)
  rw [sizes, arcs]
  simp only [cheapest]
  rw [direction_sum p (fun i => leastWidth p budget i - 1),
    direction_sum p (fun i => 2 * leastWidth p budget i - 1)]

theorem label_cardinality {A : Type} {n : Nat} {items : List A} {label : A → Fin n}
    (verified : DeletionFiniteLabels.Certified items label) : items.length = n := by
  have size := DeletionFiniteLabels.count verified (fun _ => true)
  have filterAll {T : Type} (xs : List T) : xs.filter (fun _ => true) = xs := by
    induction xs with
    | nil => rfl
    | cons x rest ih => simp [ih]
  simpa [TightCoverBudget.selectedCount, Function.comp_def, filterAll] using size

theorem labeled_sizes {n m : Nat} {p : Fan n} {l : Layout p} {raw : TightCoverBudget.Edges m}
    {v : DeletionAsymmetricPorts.Vertex l → Fin m}
    {a : DeletionAsymmetricPorts.Arc l → Fin raw.length}
    (shape : DeletionPortRaw.Shape l raw v a) : (m, raw.length) = sizes l :=
  Prod.ext ((label_cardinality shape.vertexLabels).symm.trans (vertex_length l))
    ((label_cardinality shape.arcLabels).symm.trans (arc_length l))

theorem labeled_minimum {n m r : Nat} {p : Fan n} {l : Layout p} {budget : Nat}
    (nonempty : p.edges ≠ []) (accepted : DeletionBitmapCoverGuard.check (costs l) budget = true)
    {raw : TightCoverBudget.Edges m} {minimum : TightCoverBudget.Edges r}
    {v : DeletionAsymmetricPorts.Vertex l → Fin m}
    {a : DeletionAsymmetricPorts.Arc l → Fin raw.length}
    {u : DeletionAsymmetricPorts.Vertex (cheapest p budget) → Fin r}
    {b : DeletionAsymmetricPorts.Arc (cheapest p budget) → Fin minimum.length}
    (candidate : DeletionPortRaw.Shape l raw v a)
    (optimum : DeletionPortRaw.Shape (cheapest p budget) minimum u b) :
    r ≤ m ∧ minimum.length ≤ raw.length := by
  have best := sizes_minimum l budget nonempty accepted
  rw [← labeled_sizes candidate, ← labeled_sizes optimum] at best
  exact best

def cheapest_witnesses {n m : Nat} {p : Fan n} {budget : Nat} (nonempty : p.edges ≠ [])
    {raw : TightCoverBudget.Edges m}
    {v : DeletionAsymmetricPorts.Vertex (cheapest p budget) → Fin m}
    {a : DeletionAsymmetricPorts.Arc (cheapest p budget) → Fin raw.length}
    (shape : DeletionPortRaw.Shape (cheapest p budget) raw v a) :
    WitnessEquiv (DeletionPortRaw.RawWords raw budget)
      {w : DeletionPortRaw.RawMask raw // TightCoverBudget.covers p.edges (fun i => w (a (.internal i))) ∧
        TightCoverBudget.selectedCount w ≤ budget} :=
  DeletionPortRaw.witnesses shape budget
    (DeletionBitmapCoverGuard.certifies (costs (cheapest p budget)) budget nonempty
      (cheapest_passes p budget nonempty))

theorem tight_typed {n : Nat} {p : Fan n} (l : Layout p) (nonempty : p.edges ≠ [])
    (accepted : DeletionBitmapCoverGuard.check (costs l) (DeletionCoverWidthMinimum.lower p.edges) = true)
    (w : DeletionAsymmetricPorts.Arc l → Bool) :
    DeletionPortRaw.accepted l (DeletionCoverWidthMinimum.lower p.edges) w ↔
      (TightCoverBudget.covers p.edges (DeletionAsymmetricPorts.core w) ∧
        TightCoverBudget.selectedCount (DeletionAsymmetricPorts.core w) = DeletionCoverWidthMinimum.lower p.edges) ∧
      w = DeletionPortRaw.extend (DeletionAsymmetricPorts.core w) := by
  let budget := DeletionCoverWidthMinimum.lower p.edges
  let core := DeletionAsymmetricPorts.core w
  have law := DeletionCoverGuard.accepted_iff (costs l) budget
    (DeletionBitmapCoverGuard.certifies (costs l) budget nonempty accepted)
    core (DeletionAsymmetricPorts.deletedAux l w).length (DeletionAsymmetricPorts.DAG l w)
    (DeletionAsymmetricPorts.weighted_charges l w) (DeletionAsymmetricPorts.cover_acyclic l w)
  change (DeletionAsymmetricPorts.DAG l w ∧
    TightCoverBudget.selectedCount core + (DeletionAsymmetricPorts.deletedAux l w).length ≤ budget) ↔ _
  rw [law]
  constructor
  · intro ⟨cover, within⟩
    have floor : budget ≤ TightCoverBudget.selectedCount core :=
      DeletionCliqueBudget.cover_floor p.edges (DeletionGreedyCliques.owner p.edges)
        (DeletionGreedyCliques.owner_cliques p.edges) core cover
    have exactWidth : TightCoverBudget.selectedCount core = budget := by omega
    have empty : (DeletionAsymmetricPorts.deletedAux l w).length = 0 := by omega
    exact ⟨⟨cover, exactWidth⟩, (DeletionPortRaw.cleared_aux w empty).symm⟩
  · rintro ⟨⟨cover, spent⟩, restored⟩
    have empty : DeletionAsymmetricPorts.deletedAux l w = [] :=
      restored.symm ▸ DeletionPortRaw.extension_aux_empty core
    exact ⟨cover, by simpa only [empty, List.length_nil, Nat.add_zero] using Nat.le_of_eq spent⟩

def tight_witnesses {n m : Nat} {p : Fan n} {l : Layout p} {raw : TightCoverBudget.Edges m}
    {v : DeletionAsymmetricPorts.Vertex l → Fin m}
    {a : DeletionAsymmetricPorts.Arc l → Fin raw.length}
    (shape : DeletionPortRaw.Shape l raw v a) (nonempty : p.edges ≠ [])
    (accepted : DeletionBitmapCoverGuard.check (costs l) (DeletionCoverWidthMinimum.lower p.edges) = true) :
    WitnessEquiv (DeletionPortRaw.RawWords raw (DeletionCoverWidthMinimum.lower p.edges))
      {w // TightCoverBudget.covers p.edges w ∧
        TightCoverBudget.selectedCount w = DeletionCoverWidthMinimum.lower p.edges} :=
  (DeletionPortRaw.typedWitnesses shape _).trans
    (DeletionCliqueAdapters.codec _ _ DeletionPortRaw.extend DeletionAsymmetricPorts.core
      (fun _ => rfl) (tight_typed l nonempty accepted)).symm

end NPFormal.DeletionGuardedPortMinimum
