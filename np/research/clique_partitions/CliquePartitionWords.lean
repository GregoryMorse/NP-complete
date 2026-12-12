import NPFormal.GraphComplements
import NPFormal.FiniteResolution
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CliquePartitionWords

abbrev Word (n : Nat) := Fin n → Nat

def Growth {n : Nat} (w : Word n) : Prop :=
  ∀ i c,c<w i → ∃ j : Fin n,j.val<i.val ∧ w j=c

theorem growth_stepwise {n : Nat} (w : Word n) :
    Growth w ↔ ∀ i, w i=0 ∨ ∃ j : Fin n,j.val<i.val ∧ w i≤w j+1 := by
  constructor
  · intro native i
    by_cases zero : w i=0
    · exact .inl zero
    · obtain ⟨j,prior,eq⟩ := native i (w i-1) (by omega)
      exact .inr ⟨j,prior,by omega⟩
  · intro step i
    have lower_seen : ∀ k,∀ i : Fin n,i.val=k →
        ∀ c,c<w i → ∃ j : Fin n,j.val<i.val ∧ w j=c := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k lower =>
        intro i atI c small
        rcases step i with zero | ⟨j,prior,stepBound⟩
        · omega
        · by_cases eq : w j=c
          · exact ⟨j,prior,eq⟩
          · obtain ⟨b,early,label⟩ := lower j.val (by omega) j rfl c (by omega)
            exact ⟨b,Nat.lt_trans early prior,label⟩
    exact lower_seen i.val i rfl

theorem growth_label {n : Nat} (w : Word n) (growth : Growth w) (i : Fin n) : w i≤i.val := by
  have bound : ∀ k,∀ j : Fin n,j.val=k → w j≤k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k lower =>
      intro j atJ
      by_cases good : w j≤k
      · exact good
      · obtain ⟨before,early,label⟩ := growth j k (by omega)
        have prior := lower before.val (by omega) before rfl
        omega
  exact bound i.val i rfl

theorem growth_unique {n : Nat} {u w : Word n} (uGrowth : Growth u) (wGrowth : Growth w)
    (same : ∀ a b : Fin n,a.val<b.val → (u a=u b ↔ w a=w b)) : u=w := by
  funext i
  have bound : ∀ k,∀ j : Fin n,j.val=k → u j=w j := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k lower =>
      intro j atJ
      apply Nat.le_antisymm
      · apply Nat.le_of_not_gt
        intro gap
        obtain ⟨a,prior,eq⟩ := uGrowth j (w j) gap
        have agreement := lower a.val (by omega) a rfl
        have clash : w a=w j := agreement.symm.trans eq
        have sameLabel := (same a j prior).mpr clash
        omega
      · apply Nat.le_of_not_gt
        intro gap
        obtain ⟨a,prior,eq⟩ := wGrowth j (u j) gap
        have agreement := lower a.val (by omega) a rfl
        have clash : u a=u j := agreement.trans eq
        have sameLabel := (same a j prior).mp clash
        omega
  exact bound i.val i rfl

def Bounded {n : Nat} (w : Word n) (k : Nat) : Prop := ∀ i,w i<k

theorem cap_iff {n : Nat} (w : Word n) (grows : Growth w) (k : Nat) :
    Bounded w (min n k) ↔ Bounded w k := by
  constructor
  · intro h i
    exact Nat.lt_of_lt_of_le (h i) (Nat.min_le_right _ _)
  · intro h i
    exact Nat.lt_min.mpr ⟨Nat.lt_of_le_of_lt (growth_label w grows i) i.isLt,h i⟩

def Compatible (g : SymmetricGraphs.Instance) (w : Word g.n) : Prop :=
  ∀ a b,a.val<b.val → w a=w b → g.adjacent a b=true

def Proper (g : SymmetricGraphs.Instance) (w : Word g.n) : Prop :=
  ∀ a b,a.val<b.val → g.adjacent a b=true → w a≠w b

theorem proper_complement (g : SymmetricGraphs.Instance) (w : Word g.n) :
    Proper g w ↔ Compatible (GraphComplements.complement g) w := by
  have adj (a b : Fin g.n) (order : a.val<b.val) :
      (GraphComplements.complement g).adjacent a b=true ↔ g.adjacent a b=false := by
    rw [GraphComplements.offdiagonal g a b (Fin.ne_of_lt order)]
    cases g.adjacent a b <;> decide
  constructor
  · intro h a b order eq
    apply (adj a b order).mpr
    exact Bool.eq_false_iff.mpr (fun edge => h a b order edge eq)
  · intro h a b order edge eq
    have none := (adj a b order).mp (h a b order eq)
    rw [edge] at none
    contradiction

theorem compatible_complement (g : SymmetricGraphs.Instance) (w : Word g.n) :
    Compatible g w ↔ Proper (GraphComplements.complement g) w := by
  have twice : Compatible (GraphComplements.complement (GraphComplements.complement g)) w ↔ Compatible g w := by
    change (∀ a b : Fin g.n,a.val<b.val → w a=w b →
      (GraphComplements.complement (GraphComplements.complement g)).adjacent a b=true) ↔ _
    unfold Compatible
    refine forall_congr' (fun a => forall_congr' (fun b => ?_))
    apply forall_congr'
    intro order
    rw [GraphComplements.double_offdiagonal _ a b (Fin.ne_of_lt order)]
  exact ((proper_complement (GraphComplements.complement g) w).trans twice).symm

structure Instance where
  graph : SymmetricGraphs.Instance
  bound : Int

def valid (p : Instance) (w : Word p.graph.n) : Prop :=
  0≤p.bound ∧ Bounded w p.bound.toNat ∧ Growth w ∧ Compatible p.graph w

def problem : Problem := ⟨Instance,fun p => Word p.graph.n,valid⟩

def emptyGraph (n : Nat) : SymmetricGraphs.Instance := ⟨n,fun _ _ => false,fun _ _ => rfl⟩
def rejected : Instance := ⟨emptyGraph 0,-1⟩

theorem negative_empty (p : Instance) (negative : p.bound<0) (w : Solutions problem p) : False :=
  (Int.not_le.mpr negative) w.property.1

structure Coloring where
  graph : SymmetricGraphs.Instance
  colors : Nat

def colorValid (p : Coloring) (w : Word p.graph.n) : Prop :=
  Bounded w p.colors ∧ Growth w ∧ Proper p.graph w

def colorProblem : Problem := ⟨Coloring,fun p => Word p.graph.n,colorValid⟩

def complemented (g : SymmetricGraphs.Instance) (k : Nat) : Instance :=
  ⟨GraphComplements.complement g,k⟩

theorem complemented_valid (g : SymmetricGraphs.Instance) (k : Nat) (w : Word g.n) :
    colorValid ⟨g,k⟩ w ↔ valid (complemented g k) w := by
  change Bounded w k ∧ Growth w ∧ Proper g w ↔
    0≤(k : Int) ∧ Bounded w k ∧ Growth w ∧ Compatible (GraphComplements.complement g) w
  rw [← proper_complement]
  exact ⟨fun h => ⟨Int.natCast_nonneg k,h⟩,And.right⟩

def fromColoring : ParsimoniousReduction colorProblem problem where
  map p := complemented p.graph (min p.graph.n p.colors)
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (fun w => by
    apply Iff.trans ?_ (complemented_valid p.graph _ w)
    exact ⟨fun h => ⟨(cap_iff w h.2.1 _).mpr h.1,h.2⟩,
      fun h => ⟨(cap_iff w h.2.1 _).mp h.1,h.2⟩⟩)

def falseColoring : Coloring := ⟨emptyGraph 1,0⟩

theorem false_coloring_empty (w : Solutions colorProblem falseColoring) : False := by
  have impossible := w.property.1 (0 : Fin 1)
  change w.val (0 : Fin 1)<0 at impossible
  omega

def colorOutput (p : Instance) : Coloring :=
  if p.bound<0 then falseColoring else ⟨GraphComplements.complement p.graph,min p.graph.n p.bound.toNat⟩

def toColoring : ParsimoniousReduction problem colorProblem where
  map := colorOutput
  witnesses p := by
    change WitnessEquiv (Solutions problem p) (Solutions colorProblem (colorOutput p))
    by_cases negative : p.bound<0
    · have output : colorOutput p=falseColoring := ite_eq_left negative
      rw [output]
      exact FiniteResolution.empty (negative_empty p negative) false_coloring_empty
    · have output : colorOutput p=
          ⟨GraphComplements.complement p.graph,min p.graph.n p.bound.toNat⟩ := ite_eq_right negative
      rw [output]
      apply (WitnessEquiv.refl _).restrict
      intro w
      exact ⟨fun h => ⟨(cap_iff w h.2.2.1 _).mpr h.2.1,h.2.2.1,
                      (compatible_complement p.graph w).mp h.2.2.2⟩,
        fun h => ⟨Int.le_of_not_gt negative,(cap_iff w h.2.1 _).mp h.1,h.2.1,
                  (compatible_complement p.graph w).mpr h.2.2⟩⟩

def edgeMask (p : Instance) (w : Solutions problem p) :
    Fin (GraphComplements.edgeCount p.graph) → Bool :=
  fun i =>
    let e := (FiniteGraphCounts.edges p.graph.adjacent).get i
    decide (w.val e.1=w.val e.2)

theorem edge_mask_injective (p : Instance) : Function.Injective (edgeMask p) := by
  intro u w same
  apply Subtype.ext
  apply growth_unique u.property.2.2.1 w.property.2.2.1
  intro a b order
  by_cases edge : p.graph.adjacent a b=true
  · have member : (a,b) ∈ FiniteGraphCounts.edges p.graph.adjacent :=
      List.mem_filter.mpr ⟨(PermutationMatrix.mem_pairs _ a b).mpr order,edge⟩
    obtain ⟨i,atI⟩ := List.mem_iff_get.mp member
    have equal := congrFun same i
    change (decide (u.val ((FiniteGraphCounts.edges p.graph.adjacent).get i).1=
      u.val ((FiniteGraphCounts.edges p.graph.adjacent).get i).2))=
      decide (w.val ((FiniteGraphCounts.edges p.graph.adjacent).get i).1=
      w.val ((FiniteGraphCounts.edges p.graph.adjacent).get i).2) at equal
    rw [atI] at equal
    constructor
    · intro h
      exact of_decide_eq_true (equal.symm.trans (decide_eq_true h))
    · intro h
      exact of_decide_eq_true (equal.trans (decide_eq_true h))
  · exact ⟨fun h => (edge (u.property.2.2.2 a b order h)).elim,
      fun h => (edge (w.property.2.2.2 a b order h)).elim⟩

end NPFormal.CliquePartitionWords
