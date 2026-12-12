import PartitionOneHotDomains
import NPFormal.BinaryWidths
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.NormalizedColorLayout
open CliquePartitionWords PartitionDomains

def cap (p : Coloring) : Nat := min p.graph.n p.colors

def Width (p : Coloring) : Nat := BinaryWidths.width (cap p-1)

theorem capped_colors (p : Coloring) (w : Word p.graph.n) :
    colorValid p w ↔ colorValid ⟨p.graph,cap p⟩ w :=
  ⟨fun h => ⟨(cap_iff w h.2.1 _).mpr h.1,h.2⟩,
   fun h => ⟨(cap_iff w h.2.1 _).mp h.1,h.2⟩⟩

theorem root_zero (p : Coloring) (w : Solutions colorProblem p) (i : Fin p.graph.n) (first : i.val=0) :
    w.val i=0 := by
  have fits := growth_label w.val w.property.2.1 i
  omega

theorem local_checks (p : Coloring) (w : Word p.graph.n) : colorValid p w ↔
    Bounded w (cap p) ∧ (∀ i,w i=0 ∨ ∃ j : Fin p.graph.n,j.val<i.val ∧ w j+1=w i) ∧ Proper p.graph w := by
  rw [capped_colors p w]
  exact and_congr Iff.rfl (and_congr (PartitionOneHotDomains.predecessor w) Iff.rfl)

def edgeless (n k : Nat) : Coloring := ⟨emptyGraph n,k⟩

def realize (n k : Nat) (i : Fin n) (a : Fin (labels k i)) : Solutions colorProblem (edgeless n k) := by
  have fit := Nat.lt_min.mp a.isLt
  refine ⟨fun j => min j.val a.val,fun j => Nat.lt_of_le_of_lt (Nat.min_le_right _ _) fit.2,?_,?_⟩
  · intro j c low
    obtain ⟨early,under⟩ := Nat.lt_min.mp low
    exact ⟨⟨c,Nat.lt_trans early j.isLt⟩,early,Nat.min_eq_left (Nat.le_of_lt under)⟩
  · intro _ _ _ edge
    cases edge

theorem realizes (n k : Nat) (i : Fin n) (a : Fin (labels k i)) : (realize n k i a).val i=a.val :=
  Nat.min_eq_right (Nat.le_of_lt_succ (Nat.lt_min.mp a.isLt).1)

theorem row_capacity (n k : Nat) (i : Fin n) (b : Nat)
    (write : Solutions colorProblem (edgeless n k) → (Fin b → Bool))
    (read : (Fin b → Bool) → Nat) (retained : ∀ w,read (write w)=w.val i) : labels k i≤2^b := by
  apply FiniteGraphCounts.retained_vertices (fun a => (BitCodes.equivalence b).encode (write (realize n k i a)))
  intro a c same
  have word := (BitCodes.equivalence b).encode_injective same
  apply Fin.ext
  simpa only [retained,realizes] using congrArg read word

theorem uniform_width_minimum (n k b : Nat) (live : 0<n) (positive : 0<b)
    (write : Solutions colorProblem (edgeless n k) → (Fin b → Bool))
    (read : (Fin b → Bool) → Nat) (retained : ∀ w,read (write w)=w.val (⟨n-1,by omega⟩ : Fin n)) :
    Width (edgeless n k)≤b := by
  let final : Fin n := ⟨n-1,by omega⟩
  have fit := row_capacity n k final b write read retained
  have bottom : labels k final=cap (edgeless n k) := by
    have order : n-1+1=n := by omega
    simpa [labels,final,cap,edgeless,emptyGraph] using congrArg (min · k) order
  rw [bottom] at fit
  have big : 0<2^b := Nat.two_pow_pos b
  exact BinaryWidths.minimum _ _ positive (by omega)

end NPFormal.NormalizedColorLayout
