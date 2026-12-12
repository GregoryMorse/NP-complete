import CoreThresholdRank
import SparseThresholdCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SparseSubsetLayouts
open SubsetDuality (Kind Instance problem output)
open GraphComplements (edgeCount)
open SubsetCountBounds (models equivalent_count)
open CoreThresholdRank (core)
open BitThresholdRank (tail)
open MemoThresholdRank (fast)

inductive Shape
  | empty | edge | path | matching
  deriving DecidableEq, Repr

def width : Shape → Nat
  | .empty => 0
  | .edge => 2
  | .path => 3
  | .matching => 4

def pairs : (s : Shape) → List (Fin (width s) × Fin (width s))
  | .empty => []
  | .edge => ([(0,1)] : List (Fin 2 × Fin 2))
  | .path => ([(0,1),(0,2)] : List (Fin 3 × Fin 3))
  | .matching => ([(0,1),(2,3)] : List (Fin 4 × Fin 4))

def edgeSize : Shape → Nat
  | .empty => 0
  | .edge => 1
  | _ => 2

def lifted (s : Shape) (t : Nat) : List (Fin (width s+t) × Fin (width s+t)) :=
  (pairs s).map fun (a,b) => (a.castAdd t,b.castAdd t)

theorem ordered (s : Shape) : ∀ p : Fin (width s) × Fin (width s),
    p∈pairs s → p.1.val<p.2.val := by cases s <;> decide +kernel

theorem lifted_order (s : Shape) (t : Nat) (p : Fin (width s+t) × Fin (width s+t)) :
    p∈lifted s t → p.1.val<p.2.val := by
  intro seen
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp seen
  exact ordered s q h

abbrev graph (s : Shape) (t : Nat) : SymmetricGraphs.Instance where
  n := width s+t
  adjacent a b := (lifted s t).contains (a,b) || (lifted s t).contains (b,a)
  symmetric _ _ := Bool.or_comm _ _

def input (s : Shape) (t k : Nat) : Instance := ⟨graph s t,k⟩

def target (kind : Kind) (s : Shape) (t k : Nat) : Instance :=
  output .independent kind (input s t k)

def accepts (s : Shape) (w : Fin (width s) → Bool) : Bool :=
  !(pairs s).any (fun (a,b) => w a && w b)

theorem independent (s : Shape) (t : Nat) (w : Fin (width s+t) → Bool) :
    VertexSubsets.independent (graph s t) w ↔ accepts s (core w)=true := by
  simp only [accepts,Bool.not_eq_true',List.any_eq_false]
  constructor
  · intro proper p seen
    let a := p.1.castAdd t
    let b := p.2.castAdd t
    have order := ordered s p seen
    have different : a≠b := fun same => (Nat.lt_irrefl p.2.val) (by
      have eq := congrArg Fin.val same
      exact eq ▸ order)
    have edge : (graph s t).adjacent a b=true := by
      apply Bool.or_eq_true_iff.mpr
      exact Or.inl (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p,seen,rfl⟩))
    exact fun both => proper a b different edge (Bool.and_eq_true_iff.mp both)
  · intro good a b _ adjacent both
    change ((lifted s t).contains (a,b) || (lifted s t).contains (b,a))=true at adjacent
    rcases Bool.or_eq_true_iff.mp adjacent with seen | seen
    · obtain ⟨p,h,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp seen)
      have no := good p h
      change ¬(w (p.1.castAdd t) && w (p.2.castAdd t))=true at no
      rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2] at no
      exact no (Bool.and_eq_true_iff.mpr both)
    · obtain ⟨p,h,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp seen)
      have no := good p h
      change ¬(w (p.1.castAdd t) && w (p.2.castAdd t))=true at no
      rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2] at no
      exact no (Bool.and_eq_true_iff.mpr ⟨both.2,both.1⟩)

theorem independent_valid (s : Shape) (t k : Nat) (w : Fin (width s+t) → Bool) :
    SubsetDuality.valid .independent (input s t k) w ↔
      accepts s (core w)=true ∧ k≤VertexSubsets.card w := by
  change (((k : Nat) : Int)≤(VertexSubsets.card w : Int) ∧ VertexSubsets.independent (graph s t) w) ↔ _
  rw [Int.ofNat_le,independent]
  exact and_comm

def size (s : Shape) (t k : Nat) : Nat := CoreThresholdRank.size (width s) t k (accepts s)

def code (kind : Kind) (s : Shape) (t k : Nat) :
    WitnessEquiv (Fin (size s t k)) (Solutions (problem kind) (target kind s t k)) :=
  (CoreThresholdRank.rank (width s) t k (accepts s)).symm.trans
    (((WitnessEquiv.refl _).restrict _ _ (fun w => (independent_valid s t k w).symm)).trans
      ((SubsetDuality.reduction .independent kind).witnesses (input s t k)))

theorem target_count (kind : Kind) (s : Shape) (t k : Nat) :
    models kind (target kind s t k)=size s t k := by
  simpa only [finEnumeration,List.length_finRange] using
    equivalent_count kind _ (code kind s t k).symm (finEnumeration _)

theorem edge_list (s : Shape) (t : Nat) :
    (ThreeColorExtension.edges (graph s t)).Perm (lifted s t) := by
  have unique : (pairs s).Nodup := by cases s <;> decide +kernel
  have distinct : (lifted s t).Nodup := unique.map _ (fun a b ne eq => ne (Prod.ext
    (Fin.ext (congrArg (fun e => e.1.val) eq)) (Fin.ext (congrArg (fun e => e.2.val) eq))))
  apply (List.perm_ext_iff_of_nodup (ThreeColorExtension.edges_unique _) distinct).mpr
  rintro ⟨a,b⟩
  rw [ThreeColorExtension.mem_edges]
  change a.val<b.val ∧ ((lifted s t).contains (a,b) || (lifted s t).contains (b,a))=true ↔ _
  simp only [Bool.or_eq_true_iff,List.contains_iff_mem]
  constructor
  · rintro ⟨before,seen | swapped⟩
    · exact seen
    · have impossible := lifted_order s t (b,a) swapped
      simp only at impossible
      omega
  · intro seen
    exact ⟨lifted_order s t (a,b) seen,Or.inl seen⟩

theorem edges (s : Shape) (t : Nat) : edgeCount (graph s t)=edgeSize s := by
  change (ThreeColorExtension.edges (graph s t)).length=edgeSize s
  rw [(edge_list s t).length_eq,lifted,List.length_map]
  cases s <;> rfl

theorem target_order (kind : Kind) (s : Shape) (t k : Nat) :
    (target kind s t k).graph.n=width s+t := by cases kind <;> rfl

theorem target_edges (kind : Kind) (h : kind≠.clique) (s : Shape) (t k : Nat) :
    edgeCount (target kind s t k).graph=edgeSize s := by
  cases kind
  · exact edges s t
  · exact edges s t
  · exact (h rfl).elim

theorem target_threshold (kind : Kind) (s : Shape) (t k : Nat) :
    (target kind s t k).bound=if kind=.cover then ((width s+t : Nat) : Int)-k else (k : Int) := by
  cases kind <;> rfl

theorem cutoff (s : Shape) (t k : Nat) (live : 0<size s t k) : k≤width s+t := by
  have valid := (CoreThresholdRank.rank (width s) t k (accepts s)).decode ⟨0,live⟩
  exact Nat.le_trans valid.property.2 (PinnedThresholdCounts.card_capped valid.val)

theorem empty_size (t k : Nat) : size .empty t k=tail t k := MemoThresholdRank.fast_eq t k

theorem edge_size (t k : Nat) : size .edge t k=tail t k+2*tail t (k-1) := by
  change (fast t k+fast t (k-1))+(fast t (k-1)+0)=_
  simp only [MemoThresholdRank.fast_eq]
  omega

theorem path_size (t k : Nat) :
    size .path t k=tail t k+3*tail t (k-1)+tail t (k-2) := by
  change ((fast t k+fast t (k-1))+(fast t (k-1)+fast t ((k-1)-1)))+
    ((fast t (k-1)+0)+(0+0))=_
  simp only [MemoThresholdRank.fast_eq,Nat.sub_sub,show 1+1=2 by rfl]
  omega

theorem matching_size (t k : Nat) :
    size .matching t k=tail t k+4*tail t (k-1)+4*tail t (k-2) := by
  change ((fast t k+fast t (k-1))+(fast t (k-1)+0))+
    ((fast t (k-1)+fast t ((k-1)-1))+(fast t ((k-1)-1)+0))+
    (((fast t (k-1)+fast t ((k-1)-1))+(fast t ((k-1)-1)+0))+
      ((0+0)+(0+0)))=_
  simp only [MemoThresholdRank.fast_eq,Nat.sub_sub,show 1+1=2 by rfl]
  omega

def formula (s : Shape) (n k : Nat) : Nat :=
  match s with
  | .empty => tail n k
  | .edge => tail n k-tail (n-2) (k-2)
  | .path => tail n k+tail (n-3) (k-3)-2*tail (n-2) (k-2)
  | .matching => tail n k+tail (n-4) (k-4)-2*tail (n-2) (k-2)

theorem size_formula (s : Shape) (t k : Nat) : size s t k=formula s (width s+t) k := by
  cases s with
  | empty => simp only [empty_size,formula,width,Nat.zero_add]
  | edge =>
    rw [edge_size]
    simp only [width,formula,show 2+t=t+2 by omega,show t+2-2=t by omega,
      tail,Nat.sub_sub,show 1+1=2 by rfl]
    omega
  | path =>
    rw [path_size]
    simp only [width,formula,show 3+t=t+3 by omega,show t+3-3=t by omega,
      show t+3-2=t+1 by omega,tail,Nat.sub_sub,show 1+1=2 by rfl,show 2+1=3 by rfl]
    omega
  | matching =>
    rw [matching_size]
    simp only [width,formula,show 4+t=t+4 by omega,show t+4-4=t by omega,
      show t+4-2=t+2 by omega,tail,Nat.sub_sub,show 1+1=2 by rfl,show 2+1=3 by rfl,
      show 3+1=4 by rfl]
    omega

theorem realize_spectrum {n k e q : Nat} (large : 4≤n) (small : e≤2)
    (seen : q∈SparseThresholdCounts.spectra n k e) :
    ∃ s : Shape, edgeSize s=e ∧ width s≤n ∧ size s (n-width s) k=q := by
  have fits (s : Shape) : width s≤n := by
    have core : width s≤4 := by cases s <;> decide
    exact Nat.le_trans core large
  have eq (s : Shape) : size s (n-width s) k=formula s n k := by
    rw [size_formula,show width s+(n-width s)=n by have := fits s; omega]
  have cases : e=0 ∨ e=1 ∨ e=2 := by omega
  rcases cases with rfl|rfl|rfl
  · simp only [SparseThresholdCounts.spectra,List.mem_singleton] at seen
    exact ⟨.empty,rfl,fits _,(eq _).trans seen.symm⟩
  · simp only [SparseThresholdCounts.spectra,List.mem_singleton] at seen
    exact ⟨.edge,rfl,fits _,(eq _).trans seen.symm⟩
  · simp [SparseThresholdCounts.spectra] at seen
    rcases seen with first | second
    · exact ⟨.path,rfl,fits _,(eq _).trans first.symm⟩
    · exact ⟨.matching,rfl,fits _,(eq _).trans second.symm⟩

end NPFormal.SparseSubsetLayouts
