import DeletionFanState
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionFanProduct
open TightCoverBudget DeletionFan DeletionFanCells DeletionFanCutTransport
open DeletionPortSwitches (Islands)
open DeletionPortProduct (Certificate Cover one_selected)
open DeletionFanState (State replacement_state valid_graph)

abbrev FanWords {n : Nat} (p : Fan n) (mode : Mode) (k : Nat) := {w // accepts p mode k w}

def widen (v : Fin 2) : Fin 3 := ⟨v.val,by have bound := v.isLt; omega⟩

def binary {n : Nat} {p : Fan n} {b : Islands p} (bits : Mark b → Fin 2) : Mark b → Fin 3 :=
  fun i => widen (bits i)

def readBinary (right : Bool) : Fin 2 := if right then 1 else 0

def coreTags {n q : Nat} {p : Fan n} {b : Islands p} (a : Cover p q) : Mark b → Fin 2 :=
  fun i => readBinary (a.val (edge p i.val).2)

theorem binary_no_satellites {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool}
    (state : State b w) (bits : Mark b → Fin 2) (s : Satellite p) : replace w (binary bits) (.inr s)=false := by
  by_cases marked : b.marked s.1=true
  · let i : Mark b := ⟨s.1,marked⟩
    have equal : (.inr s : Vertex p)=slot i 2 := congrArg Sum.inr (satellite_unique s marked)
    rw [equal,replace_at]
    apply decide_eq_false
    intro impossible
    have val : (bits i).val=2 := congrArg Fin.val impossible
    have lt := (bits i).isLt
    omega
  · exact (replacement_state state (binary bits)).noAuxOutside s (Bool.eq_false_iff.mpr marked)

theorem no_auxiliary {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool}
    (state : State b w) (bits : Mark b → Fin 2) : deletedAux p (replace w (binary bits))=[] := by
  unfold deletedAux
  apply List.filter_eq_nil_iff.mpr
  intro s _
  exact Bool.eq_false_iff.mp (binary_no_satellites state bits s)

def to_cover {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q)
    {w : Vertex p → Bool} (state : State b w) (spent : cuts p w=n-q) (bits : Mark b → Fin 2) : Cover p q := by
  let after := replace w (binary bits)
  have adjacentState := replacement_state state (binary bits)
  have cover : covers p.edges (coreMask after) := by
    intro e member
    obtain ⟨i,matchEdge⟩ := List.mem_iff_get.mp member
    have equal : edge p i=e := matchEdge
    rw [← equal]
    by_cases left : after (.inl (edge p i).1)=true
    · exact Bool.or_eq_true_iff.mpr (Or.inl left)
    · apply Bool.or_eq_true_iff.mpr
      apply Or.inr
      apply Decidable.byContradiction
      intro notRight
      have right := Bool.eq_false_iff.mpr notRight
      let s : Satellite p := ⟨i,⟨0,c.positive i⟩⟩
      have active := (DeletionFanState.satellite_cut_iff adjacentState s).mpr ⟨Bool.eq_false_iff.mpr left,right⟩
      have clear := binary_no_satellites state bits s
      change after (.inr s)=false at clear
      change after (.inr s)=true at active
      rw [clear] at active
      contradiction
  have kept := replacement_size state.localCuts (binary bits)
  rw [spent,cut_size,no_auxiliary state bits,List.length_nil,Nat.add_zero] at kept
  exact ⟨coreMask after,cover,kept⟩

theorem binary_read : ∀ a : Fin 2, readBinary (decide (widen a=1))=a := by decide

theorem read_core {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q) (a : Cover p q) :
    read (extend a.val) (b:=b)=binary (coreTags a) := by
  funext i
  have left := one_selected c a (i.val,false) i.property
  change a.val (edge p i.val).1=(false == a.val (edge p i.val).2) at left
  cases right : a.val (edge p i.val).2 <;>
    simp [DeletionFanCells.read,slot,extend,left,right,readCode,binary,coreTags,readBinary,widen]

def lift {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q) (mode : Mode)
    (a : Cover p q) (choices : Mark b → Fin 3) : FanWords p mode (n-q) := by
  let state := DeletionFanState.of_cover c a
  let w := replace (extend a.val) choices
  refine ⟨w,valid_graph (replacement_state state choices) mode,?_⟩
  have same := replacement_size state.localCuts choices
  have empty : deletedAux p (extend a.val)=[] := by simp [deletedAux,extend]
  have original : cuts p (extend a.val)=n-q := by
    rw [cut_size,empty,List.length_nil,Nat.add_zero,core_restrict,a.property.2]
  rw [← cut_size]
  exact Nat.le_of_eq (same.trans original)

/-- Swap the local binary and ternary descriptions while retaining the
    entire outside mask. This avoids introducing a normalized problem. -/
def witnesses {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q) (mode : Mode) :
    WitnessEquiv (FanWords p mode (n-q) × (Mark b → Fin 2)) (Cover p q × (Mark b → Fin 3)) where
  encode x :=
    let facts := DeletionFanInventory.inventory p c.owner c.blocks c.fits c.positive b.marked
      c.protects mode x.1.val x.1.property
    let state := DeletionFanState.of_inventory c facts
    (to_cover c state ((cut_size p x.1.val).trans facts.spent) x.2,read x.1.val)
  decode x := (lift c mode x.1 x.2,coreTags x.1)
  decode_encode x := by
    let facts := DeletionFanInventory.inventory p c.owner c.blocks c.fits c.positive b.marked
      c.protects mode x.1.val x.1.property
    let state := DeletionFanState.of_inventory c facts
    have bare := extend_restrict p (replace x.1.val (binary x.2))
      (by rw [no_auxiliary state x.2]; rfl)
    apply Prod.ext
    · apply Subtype.ext
      change replace (extend (coreMask (replace x.1.val (binary x.2)))) (read x.1.val)=x.1.val
      rw [bare,replace_twice,replace_read state.localCuts]
    · funext i
      change readBinary (replace x.1.val (binary x.2) (slot i 1))=x.2 i
      rw [replace_at]
      exact binary_read (x.2 i)
  encode_decode x := by
    apply Prod.ext
    · apply Subtype.ext
      change coreMask (replace (replace (extend x.1.val) x.2) (binary (coreTags x.1)))=x.1.val
      rw [replace_twice,← read_core c x.1,replace_read (DeletionFanState.of_cover c x.1).localCuts,core_restrict]
    · funext i
      exact read_replace (extend x.1.val) x.2 i

end NPFormal.DeletionFanProduct
