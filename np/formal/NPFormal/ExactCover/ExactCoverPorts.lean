import NPFormal.ExactCover.IndexedExactCover
import NPFormal.GraphSubset.BlockTransversals
import NPFormal.GraphMap.BlockRanks
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactCoverPorts
open PermutationMatrix BlockTransversals

/-- Each row belongs to one choice block. A link compares one Boolean value
    on each of two distinct blocks. -/
structure Layout where
  rows : Nat
  blocks : Nat
  links : Nat
  owner : Fin rows → Fin blocks
  left : Fin links → Fin blocks
  right : Fin links → Fin blocks
  split : ∀ e,left e≠right e
  bit : Fin links → Fin rows → Bool

def width (two : Bool) : Nat := if two then 2 else 1

theorem width_positive (two : Bool) : 0<width two := by cases two <;> decide

def side (two : Bool) (chosen : Bool) (j : Fin (width two)) : Bool :=
  if two then j.val==1 else chosen

def keys (g : Layout) (two : Bool) :
    WitnessEquiv (Sum (Fin g.blocks) (Fin g.links × Fin (width two)))
      (Fin (g.blocks+g.links*width two)) :=
  (BlockRanks.extendRight (WitnessEquiv.finProduct g.links (width two) (width_positive two))).trans
    (BlockRanks.finSum g.blocks (g.links*width two))

def usePort (g : Layout) (e : Fin g.links) (desired : Bool) (r : Fin g.rows) : Bool :=
  if g.owner r=g.left e then g.bit e r==desired
  else if g.owner r=g.right e then (!g.bit e r)==desired
  else false

def output (g : Layout) (two : Bool) (preferred : Fin g.links → Bool) : IndexedExactCover.Instance :=
  let table := Vector.ofFn (keys g two).decode
  ⟨g.blocks+g.links*width two,g.rows,fun r c =>
    match table[c.val] with
    | .inl block => g.owner r==block
    | .inr (e,j) => usePort g e (side two (preferred e) j) r⟩

theorem output_block (g : Layout) (two : Bool) (preferred : Fin g.links → Bool) (r : Fin g.rows) (b : Fin g.blocks) :
    (output g two preferred).has r ((keys g two).encode (.inl b))=(g.owner r==b) := by
  simp only [output,Vector.getElem_ofFn,(keys g two).decode_encode]

theorem output_port (g : Layout) (two : Bool) (preferred : Fin g.links → Bool) (r : Fin g.rows)
    (e : Fin g.links) (j : Fin (width two)) :
    (output g two preferred).has r ((keys g two).encode (.inr (e,j)))=usePort g e (side two (preferred e) j) r := by
  simp only [output,Vector.getElem_ofFn,(keys g two).decode_encode]

def blockWord {n s : Nat} (owner : Fin n → Fin s) (w : Fin n → Bool) (b : Fin s) : Fin n → Bool :=
  fun r => (owner r==b) && w r

theorem block_true {n s : Nat} (owner : Fin n → Fin s) (w : Fin n → Bool) (b : Fin s) (r : Fin n) :
    blockWord owner w b r=true ↔ owner r=b ∧ w r=true := by
  simp only [blockWord,Bool.and_eq_true,beq_iff_eq]

theorem block_witnesses {n s : Nat} (owner : Fin n → Fin s) (w : Fin n → Bool) :
    (s≤VertexSubsets.card w ∧ unique owner w) ↔ (∀ b,ExactlyOne (blockWord owner w b)) := by
  constructor
  · intro ok b
    obtain ⟨r,selected,block⟩ := filled owner ⟨w,ok⟩ b
    refine ⟨⟨r,(block_true owner w b r).mpr ⟨block,selected⟩⟩,?_⟩
    intro a c first last
    obtain ⟨blockA,chosenA⟩ := (block_true owner w b a).mp first
    obtain ⟨blockC,chosenC⟩ := (block_true owner w b c).mp last
    exact ok.2 a c chosenA chosenC (blockA.trans blockC.symm)
  · intro rule
    let a := fun b => OneHotTables.selected (blockWord owner w b) (rule b)
    have markA (b : Fin s) := (block_true owner w b (a b)).mp (OneHotTables.selected_true _ (rule b))
    let pick : Section owner := ⟨a,fun i => (markA i).1⟩
    have same : mark owner pick=w := by
      funext r
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro found
        have eq := eq_of_beq found
        rw [show r=a (owner r) from eq]
        exact (markA (owner r)).2
      · intro selected
        have member := (block_true owner w (owner r) r).mpr ⟨rfl,selected⟩
        exact beq_iff_eq.mpr ((OneHotTables.bit_iff _ (rule (owner r)) r).mp member)
    rw [← same]
    exact (encode owner pick).property

def portWord (g : Layout) (w : Fin g.rows → Bool) (e : Fin g.links) (desired : Bool) : Fin g.rows → Bool :=
  fun r => usePort g e desired r && w r

theorem mark_in_block {n s : Nat} {owner : Fin n → Fin s} (pick : Section owner) (b : Fin s) (r : Fin n) :
    owner r=b ∧ mark owner pick r=true ↔ r=pick.val b := by
  constructor
  · rintro ⟨belongs,chosen⟩
    have here : r=pick.val (owner r) := eq_of_beq chosen
    rw [belongs] at here
    exact here
  · rintro rfl
    exact ⟨pick.property b,mark_selected owner pick b⟩

theorem port_support (g : Layout) (pick : Section g.owner) (e : Fin g.links) (desired : Bool) (r : Fin g.rows) :
    portWord g (mark g.owner pick) e desired r=true ↔
      (r=pick.val (g.left e) ∧ g.bit e (pick.val (g.left e))=desired) ∨
      (r=pick.val (g.right e) ∧ (!g.bit e (pick.val (g.right e)))=desired) := by
  have leftEq (same : r=pick.val (g.left e)) : g.owner r=g.left e := same.symm ▸ pick.property (g.left e)
  have rightEq (same : r=pick.val (g.right e)) : g.owner r=g.right e := same.symm ▸ pick.property (g.right e)
  by_cases first : g.owner r=g.left e
  · have other : r≠pick.val (g.right e) := fun eq => g.split e (first.symm.trans (rightEq eq))
    simp only [portWord,usePort,ite_eq_left first,Bool.and_eq_true,beq_iff_eq,other,false_and,or_false]
    constructor
    · intro h
      have present := (mark_in_block pick (g.left e) r).mp ⟨first,h.2⟩
      exact ⟨present,by simpa only [present] using h.1⟩
    · rintro ⟨rfl,matchBit⟩
      exact ⟨matchBit,mark_selected g.owner pick (g.left e)⟩
  · have other : r≠pick.val (g.left e) := fun eq => first (leftEq eq)
    by_cases last : g.owner r=g.right e
    · simp only [portWord,usePort,ite_eq_right first,ite_eq_left last,Bool.and_eq_true,beq_iff_eq,
        other,false_and,false_or]
      constructor
      · intro h
        have present := (mark_in_block pick (g.right e) r).mp ⟨last,h.2⟩
        exact ⟨present,by simpa only [present] using h.1⟩
      · rintro ⟨rfl,matchBit⟩
        exact ⟨matchBit,mark_selected g.owner pick (g.right e)⟩
    · have noRight : r≠pick.val (g.right e) := fun eq => last (rightEq eq)
      simp [portWord,usePort,first,last,other,noRight]

theorem one_pair {n : Nat} (a b : Fin n) (apart : a≠b) (left right : Bool) (w : Fin n → Bool)
    (sig : ∀ r,w r=true ↔ (r=a ∧ left=true) ∨ (r=b ∧ right=true)) :
    ExactlyOne w ↔ left≠right := by
  cases l : left <;> cases r : right
  · constructor
    · rintro ⟨⟨i,yes⟩,_⟩
      have missing := (sig i).mp yes
      simp [l,r] at missing
    · simp
  · have one (i : Fin n) : w i=true ↔ i=b := by simpa [l,r] using sig i
    exact ⟨fun _ => by decide,fun _ => ⟨⟨b,(one b).mpr rfl⟩,
      fun u v x y => ((one u).mp x).trans ((one v).mp y).symm⟩⟩
  · have one (i : Fin n) : w i=true ↔ i=a := by simpa [l,r] using sig i
    exact ⟨fun _ => by decide,fun _ => ⟨⟨a,(one a).mpr rfl⟩,
      fun u v x y => ((one u).mp x).trans ((one v).mp y).symm⟩⟩
  · constructor
    · intro one _
      have leftSeen := (sig a).mpr (Or.inl ⟨rfl,by simp [l]⟩)
      have rightSeen := (sig b).mpr (Or.inr ⟨rfl,by simp [r]⟩)
      exact apart (one.2 a b leftSeen rightSeen)
    · simp

theorem port_exact (g : Layout) (pick : Section g.owner) (e : Fin g.links) (d : Bool) :
    ExactlyOne (portWord g (mark g.owner pick) e d) ↔
      g.bit e (pick.val (g.left e))=g.bit e (pick.val (g.right e)) := by
  let left := pick.val (g.left e)
  let right := pick.val (g.right e)
  have apart : left≠right := fun eq => g.split e
    ((pick.property (g.left e)).symm.trans ((congrArg g.owner eq).trans (pick.property (g.right e))))
  have column := one_pair left right apart (g.bit e left==d) ((!g.bit e right)==d) _ (by
    intro r
    simpa only [beq_iff_eq] using port_support g pick e d r)
  apply column.trans
  cases g.bit e left <;> cases g.bit e right <;> cases d <;> decide

def agrees (g : Layout) (pick : Section g.owner) : Prop :=
  ∀ e,g.bit e (pick.val (g.left e))=g.bit e (pick.val (g.right e))

theorem valid_iff (g : Layout) (two : Bool) (preferred : Fin g.links → Bool) (w : Fin g.rows → Bool) :
    IndexedExactCover.valid (output g two preferred) w ↔
      (∀ i,ExactlyOne (blockWord g.owner w i)) ∧ (∀ e j,ExactlyOne (portWord g w e (side two (preferred e) j))) := by
  have block (i : Fin g.blocks) :
      IndexedExactCover.column (output g two preferred) w ((keys g two).encode (.inl i))=blockWord g.owner w i := by
    funext r
    exact congrArg (fun b => b && w r) (output_block g two preferred r i)
  have link (e : Fin g.links) (j : Fin (width two)) :
      IndexedExactCover.column (output g two preferred) w ((keys g two).encode (.inr (e,j)))=
        portWord g w e (side two (preferred e) j) := by
    funext r
    exact congrArg (fun b => b && w r) (output_port g two preferred r e j)
  constructor
  · intro ok
    constructor
    · intro i
      rw [← block i]
      exact (IndexedExactCover.exact_column _).mp (ok _)
    · intro e j
      rw [← link e j]
      exact (IndexedExactCover.exact_column _).mp (ok _)
  · intro ok j
    apply (IndexedExactCover.exact_column _).mpr
    rw [← (keys g two).encode_decode j]
    cases (keys g two).decode j with
    | inl i => rw [block i]; exact ok.1 i
    | inr pair => obtain ⟨e,r⟩ := pair; rw [link e r]; exact ok.2 e r

def finish (g : Layout) (two : Bool) (preferred : Fin g.links → Bool) :
    WitnessEquiv {w : selections g.owner // ∀ e j,ExactlyOne (portWord g w.val e (side two (preferred e) j))}
      (Solutions IndexedExactCover.problem (output g two preferred)) where
  encode w := ⟨w.val.val,(valid_iff g two preferred _).mpr ⟨(block_witnesses g.owner _).mp w.val.property,w.property⟩⟩
  decode w :=
    let tests := (valid_iff g two preferred _).mp w.property
    ⟨⟨w.val,(block_witnesses g.owner _).mpr tests.1⟩,tests.2⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def codec (g : Layout) (two : Bool) (preferred : Fin g.links → Bool) :
    WitnessEquiv {pick : Section g.owner // agrees g pick}
      (Solutions IndexedExactCover.problem (output g two preferred)) :=
  ((BlockTransversals.codec g.owner).restrict _ _ (fun pick => by
    constructor
    · intro ok e j
      exact (port_exact g pick e _).mpr (ok e)
    · intro good e
      exact (port_exact g pick e _).mp (good e ⟨0,width_positive two⟩))).trans (finish g two preferred)

end NPFormal.ExactCoverPorts
