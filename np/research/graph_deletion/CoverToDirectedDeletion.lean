import DeletionBidirectedView
import NPFormal.SubsetBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CoverToDirectedDeletion
open DeletionBidirectedView

structure Instance where
  graph : HamiltonianEncoding.Instance
  bound : Int

def arc {n : Nat} (adj : Fin n → Fin n → Bool) (a b : Fin n) : Prop := adj a b=true

def problem : Problem where
  Instance := Instance
  Witness p := Fin p.graph.n → Bool
  valid p w := (VertexSubsets.card w : Int)≤p.bound ∧ Acyclic (arc p.graph.adjacent) w

def bidirect (g : SymmetricGraphs.Instance) : HamiltonianEncoding.Instance :=
  ⟨g.n,true,fun a b => (a != b) && g.adjacent a b⟩

theorem arc_iff (g : SymmetricGraphs.Instance) (a b : Fin g.n) :
    arc (bidirect g).adjacent a b ↔ a≠b ∧ g.adjacent a b=true := by
  simp [arc,bidirect]

theorem acyclic_iff_cover (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) :
    Acyclic (arc (bidirect g).adjacent) w ↔ VertexSubsets.cover g w := by
  constructor
  · intro acyclic a b ne edge
    by_cases first : w a=true
    · exact Or.inl first
    by_cases last : w b=true
    · exact Or.inr last
    have x := Bool.eq_false_iff.mpr first
    have y := Bool.eq_false_iff.mpr last
    have forward := (arc_iff g a b).mpr ⟨ne,edge⟩
    have backward := (arc_iff g b a).mpr ⟨ne.symm,(g.symmetric b a).trans edge⟩
    exact False.elim (acyclic a (.append (.step forward x y) (.step backward y x)))
  · intro covers a closed
    have impossible {u v : Fin g.n} (p : Walk (arc (bidirect g).adjacent) w u v) : False := by
      induction p with
      | step adj left right =>
        obtain ⟨different,edge⟩ := (arc_iff g _ _).mp adj
        simpa [left,right] using covers _ _ different edge
      | append _ _ bad _ => exact bad
    exact impossible closed

def reduction : ParsimoniousReduction (SubsetDuality.problem .cover) problem where
  map p := ⟨bidirect p.graph,p.bound⟩
  witnesses p := (WitnessEquiv.refl _).restrict _ _
    (fun w => and_congr Iff.rfl (acyclic_iff_cover p.graph w).symm)

theorem sizes (p : SubsetDuality.Instance) :
    let t := reduction.map p
    t.graph.n=p.graph.n ∧ (HamiltonianBounds.arcs t.graph.adjacent).length=2*GraphComplements.edgeCount p.graph ∧
      t.bound=p.bound ∧ SignedWidths.width t.bound=SignedWidths.width p.bound ∧
      BinaryWidths.width (t.graph.n-1)=BinaryWidths.width (p.graph.n-1) := by
  refine ⟨rfl,?_,rfl,rfl,rfl⟩
  change (HamiltonianBounds.arcs (bidirect p.graph).adjacent).length=2*GraphComplements.edgeCount p.graph
  calc
    _ = (HamiltonianBounds.arcs p.graph.adjacent).length := by
      apply congrArg List.length
      unfold HamiltonianBounds.arcs
      apply congrArg (fun rows => (List.finRange p.graph.n).flatMap rows)
      funext a
      apply congrArg (List.map (fun b => (a,b)))
      apply congrArg (fun f => (List.finRange p.graph.n).filter f)
      funext b
      exact Bool.and_self_left (a != b) (p.graph.adjacent a b)
    _ = _ := (FiniteGraphCounts.doubled _ p.graph.symmetric).trans (Nat.mul_comm _ _)

def keepPair {n : Nat} (a b : Fin n) (v : Fin n) : Bool := !((v==a) || (v==b))

theorem stays {n : Nat} (a b v : Fin n) : keepPair a b v=false ↔ v=a ∨ v=b := by
  by_cases first : v=a
  · simp [keepPair,first]
  · simp [keepPair,first]

theorem first_edge {n : Nat} {adj : Fin n → Fin n → Prop} {w : Fin n → Bool} {a b : Fin n}
    (word : Walk adj w a b) : w a=false ∧ ∃ x,adj a x ∧ w x=false := by
  induction word with
  | step edge first last => exact ⟨first,_,edge,last⟩
  | append _ _ first _ => exact first

theorem last_edge {n : Nat} {adj : Fin n → Fin n → Prop} {w : Fin n → Bool} {a b : Fin n}
    (word : Walk adj w a b) : w b=false ∧ ∃ x,adj x b ∧ w x=false := by
  induction word with
  | step edge first last => exact ⟨last,_,edge,first⟩
  | append _ _ _ last => exact last

theorem missing_arc {n : Nat} (adj : Fin n → Fin n → Prop) (clean : ∀ a,¬adj a a)
    (a b : Fin n) (missing : ¬adj a b) : Acyclic adj (keepPair a b) := by
  intro v closed
  obtain ⟨alive,u,out,after⟩ := first_edge closed
  rcases (stays a b v).mp alive with one | two
  · subst v
    rcases (stays a b u).mp after with rfl | rfl
    · exact clean _ out
    · exact missing out
  · subst v
    obtain ⟨_,u,into,before⟩ := last_edge closed
    rcases (stays a b u).mp before with rfl | rfl
    · exact missing into
    · exact clean _ into

theorem cover_pair (g : SymmetricGraphs.Instance) (a b : Fin g.n) (ne : a≠b) :
    VertexSubsets.cover g (keepPair a b) ↔ g.adjacent a b=false := by
  constructor
  · intro ok
    cases edge : g.adjacent a b
    · rfl
    · have h := ok a b ne edge
      simp [keepPair] at h
  · intro no x y diff edge
    by_cases first : keepPair a b x=true
    · exact Or.inl first
    by_cases last : keepPair a b y=true
    · exact Or.inr last
    have keep x (h : ¬keepPair a b x=true) : x=a ∨ x=b :=
      (stays a b x).mp (Bool.eq_false_iff.mpr h)
    rcases keep x first with rfl | rfl <;> rcases keep y last with rfl | rfl
    · exact False.elim (diff rfl)
    · rw [no] at edge
      cases edge
    · rw [g.symmetric _ _,no] at edge
      cases edge
    · exact False.elim (diff rfl)

/-- Keeping only the endpoints forces both orientations of every input
    edge under pointwise equivalence of the deletion masks. -/
theorem required_arc (g : SymmetricGraphs.Instance) (adj : Fin g.n → Fin g.n → Bool)
    (clean : ∀ a,adj a a=false)
    (preserves : ∀ w,Acyclic (arc adj) w ↔ VertexSubsets.cover g w)
    (a b : Fin g.n) (ne : a≠b) (edge : g.adjacent a b=true) :
    adj a b=true := by
  have agreement := (preserves (keepPair a b)).trans (cover_pair g a b ne)
  cases h : adj a b
  · have absent : ¬arc adj a b := by simp [arc,h]
    have bad := agreement.mp (missing_arc (arc adj) (fun u => by simp [arc,clean]) a b absent)
    rw [edge] at bad
    cases bad
  · rfl

theorem arc_minimum (g : SymmetricGraphs.Instance) (adj : Fin g.n → Fin g.n → Bool)
    (clean : ∀ a,adj a a=false)
    (preserves : ∀ w,Acyclic (arc adj) w ↔ VertexSubsets.cover g w) :
    2*GraphComplements.edgeCount g≤(HamiltonianBounds.arcs adj).length := by
  let a := FiniteGraphCounts.arcEnumeration g.adjacent
  let b := FiniteGraphCounts.arcEnumeration adj
  let retain : FiniteGraphCounts.Arc g.adjacent → FiniteGraphCounts.Arc adj := fun e =>
    ⟨e.val,e.property.1,required_arc g adj clean preserves _ _ e.property.1 e.property.2⟩
  have unique : (a.values.map retain).Nodup := a.nodup.map retain (fun x y ne same => by
    apply ne
    apply Subtype.ext
    exact congrArg (fun e : FiniteGraphCounts.Arc adj => e.val) same)
  have bound := unique.length_le_of_subset (l₂:=b.values) (fun {_} _ => b.complete _)
  simp only [List.length_map,a,b,FiniteGraphCounts.arcEnumeration_length,
    FiniteGraphCounts.doubled _ g.symmetric,GraphComplements.edgeCount] at bound
  exact Nat.mul_comm _ _ ▸ bound

end NPFormal.CoverToDirectedDeletion
