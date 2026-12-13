import RankMinimum
import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverRank
open NPFormal SteinerBridge FiniteRegions

def pad (p : Cover) : Cover := ⟨p.elements,p.rows+1,Fin.cases (fun _ => false) p.has⟩

theorem firstSize (p : Cover) : rowSize (pad p) (0 : Fin (p.rows+1))=0 := by
  simp [rowSize,card,pad]

theorem nextSize (p : Cover) (r : Fin p.rows) : rowSize (pad p) r.succ=rowSize p r := by
  simp [rowSize,pad]

theorem rankPad (p : Cover) : rank (pad p)=rank p := by
  apply Nat.le_antisymm
  · apply (rankBound _ _).mpr
    intro r
    refine Fin.cases ?_ (fun i => ?_) r
    · rw [firstSize]; exact Nat.zero_le _
    · rw [nextSize]; exact sizeLe _ _
  apply (rankBound _ _).mpr
  intro i
  rw [← nextSize]
  exact sizeLe _ _

theorem validPad (p : Cover) (w : Fin (p.rows+1) → Bool) :
    IndexedExactCover.valid (pad p) w ↔ IndexedExactCover.valid p (fun i => w i.succ) := by
  unfold IndexedExactCover.valid
  apply forall_congr'
  intro e
  simp [IndexedExactCover.hits,IndexedExactCover.column,pad,List.finRange_succ,
    List.filter_map,Function.comp_def]
  rfl

def splitPad (p : Cover) : WitnessEquiv (Source (pad p)) (Source p × Bool) where
  encode w := (⟨_,(validPad p w.val).mp w.property⟩,w.val (0 : Fin (p.rows+1)))
  decode x := ⟨Fin.cases x.2 x.1.val,(validPad p _).mpr (by
    exact x.1.property)⟩
  decode_encode w := by
    apply Subtype.ext
    funext r
    refine Fin.cases ?_ (fun i => ?_) r
    · rfl
    · simp
  encode_decode x := by
    refine Prod.ext (Subtype.ext ?_) rfl
    funext i
    rfl

def doubled : UniformReduction IndexedExactCover.problem problem where
  map p := exactReduction.map (pad p)
  factor _ := 2
  positive _ := by decide
  witnesses p := ((exactReduction.witnesses (pad p)).symm.trans (splitPad p)).trans
    ((WitnessEquiv.refl _).product WitnessEquiv.boolFin)

theorem volume (p : Cover) :
    mass (List.finRange p.rows) (rowSize p)=IndexedExactCover.incidences p := by
  change mass _ (rowSize p)=mass (List.finRange p.elements) (fun e =>
    card (List.finRange p.rows) (fun i => p.has i e))
  unfold rowSize
  simp only [card_mass]
  rw [mass_swap]

theorem tape (p : Cover) : (edges p).length=p.rows+IndexedExactCover.incidences p := by
  rw [edge_count,volume]

theorem tapePad (p : Cover) : (edges (pad p)).length=(edges p).length+1 := by
  rw [edge_count,edge_count]
  change p.rows+1+mass (List.finRange (p.rows+1)) (rowSize (pad p))=_
  let f : Fin (p.rows+1) → Nat := rowSize (pad p)
  change p.rows+1+mass (List.finRange (p.rows+1)) f=_
  rw [List.finRange_succ]
  have eq : f ∘ Fin.succ=rowSize p := funext (nextSize p)
  have zero : f 0=0 := firstSize _
  unfold mass
  rw [List.map_cons,List.map_map,eq,zero,List.sum_cons]
  omega

theorem tagCost {u d c B k q m : Nat} (le : d≤u) (live : 0<d ∨ u=0)
    (h : Accounts u d c B k q) (hk : 0<k) (hq : 1<q) (bits : k≤2^m) : 1≤m := by
  have := tagMinimum le live h hk (by omega)
  by_cases z : m=0
  · simp [z] at bits
    omega
  omega

theorem fits (p : Cover) (c B : Nat) (small : c≤rank p) (e : Edge p) :
    weight (net p c B) e<2^(BinaryWidths.width (rank p)) := by
  apply Nat.lt_of_le_of_lt _ (BinaryWidths.fits _)
  cases e with
  | root i => exact sizeLe _ _
  | incidence => exact small

theorem widthFloor (p : Cover) (c B b : Nat) (positive : 0<b)
    (ok : ∀ e,weight (net p c B) e<2^b) : BinaryWidths.width (rank p)≤b := by
  by_cases z : rank p=0
  · rw [z,BinaryWidths.zero]
    exact positive
  obtain ⟨r,h⟩ := maximal p (by omega)
  exact BinaryWidths.minimum _ _ positive (h ▸ (show rowSize p r<2^b from ok (.root r)))

theorem payloadFloor (p : Cover) (c B b budget width m t : Nat)
    (positive : 0<b) (ok : ∀ e,weight (net p c B) e<2^b)
    (price : budget≤B) (nonzero : 0<width) (store : B<2^width) (extra : t≤m) :
    ((edges p).length+t)*BinaryWidths.width (rank p)+BinaryWidths.width budget ≤
    ((edges p).length+m)*b+width :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_left extra _) (widthFloor p c B b positive ok))
    (BinaryWidths.minimum _ _ nonzero (Nat.lt_of_le_of_lt price store))

end CoverRank
