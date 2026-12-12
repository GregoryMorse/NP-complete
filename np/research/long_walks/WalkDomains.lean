import WalkWords
import NPFormal.CSP.TableLabels
import NPFormal.CSP.VariableOneHot
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkDomains
open WalkPadding WalkWords FiniteDomainTables GadgetSubstitution OneHotTables

def width (g : WalkWords.Instance) (cyclic : Bool) (i : Fin g.n) : Nat :=
  g.n+(if minimum g cyclic≤i.val then 1 else 0)

def table (g : WalkWords.Instance) (cyclic : Bool) : FiniteDomainTables.Instance :=
  ⟨g.n,fun i => List.range (width g cyclic i),fun _ => List.nodup_range,[]⟩

theorem width_bound (g : WalkWords.Instance) (cyclic : Bool) (i : Fin g.n) : width g cyclic i≤g.n+1 := by
  unfold width
  split <;> omega

theorem domain_iff (g : WalkWords.Instance) (cyclic : Bool) (w : Word g.n) :
    InDomains (table g cyclic) (fun i => (w i).val) ↔
      ∀ i : Fin g.n,i.val<minimum g cyclic → Present w i := by
  change (∀ i,(w i).val∈List.range (width g cyclic i)) ↔ _
  simp only [List.mem_range]
  constructor
  · intro valid i early
    have h := valid i
    simp only [width,ite_eq_right (Nat.not_le.mpr early),Nat.add_zero] at h
    intro eq
    simp [eq] at h
  · intro choose i
    by_cases h : minimum g cyclic≤i.val
    · simpa only [width,ite_eq_left h] using (w i).isLt
    · simpa only [width,ite_eq_right h,Nat.add_zero] using present_lt w i (choose i (by omega))

def StructuralWord (g : WalkWords.Instance) (cyclic : Bool) :=
  {w : Word g.n // ∀ i : Fin g.n,i.val<minimum g cyclic → Present w i}

def domainCodec (g : WalkWords.Instance) (cyclic : Bool) :
    WitnessEquiv (StructuralWord g cyclic) {a // InDomains (table g cyclic) a} where
  encode w := ⟨fun i => (w.val i).val,(domain_iff g cyclic w.val).mpr w.property⟩
  decode w := by
    have bound (i : Fin g.n) : w.val i<width g cyclic i := List.mem_range.mp (w.property i)
    let word : Word g.n := fun i => ⟨w.val i,Nat.lt_of_lt_of_le (bound i) (width_bound g cyclic i)⟩
    exact ⟨word,(domain_iff g cyclic word).mp w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

abbrev dimension (g : WalkWords.Instance) (cyclic : Bool) := OneHotTables.dimension (table g cyclic)
abbrev View (g : WalkWords.Instance) (cyclic : Bool) := OneHotTables.view (table g cyclic)

def bits (g : WalkWords.Instance) (cyclic : Bool) : WitnessEquiv (StructuralWord g cyclic) (View g cyclic) :=
  (domainCodec g cyclic).trans (OneHotTables.words (table g cyclic))

def lit (g : WalkWords.Instance) (cyclic : Bool) (i : Fin g.n) (v : Nat)
    (present : v<width g cyclic i) : Signed (Fin (dimension g cyclic)) :=
  TableLabels.literal (table g cyclic) i v (List.mem_range.mpr present)

def real (g : WalkWords.Instance) (cyclic : Bool) (i v : Fin g.n) : Signed (Fin (dimension g cyclic)) :=
  lit g cyclic i v.val (Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _))

def endMark (g : WalkWords.Instance) (cyclic : Bool) (i : Fin g.n) (permitted : minimum g cyclic≤i.val) :
    Signed (Fin (dimension g cyclic)) := lit g cyclic i g.n (by simp [width,permitted])

theorem read (g : WalkWords.Instance) (cyclic : Bool) (w : StructuralWord g cyclic)
    (i : Fin g.n) (v : Nat) (h : v<width g cyclic i) :
    (lit g cyclic i v h).eval ((bits g cyclic).encode w).val=(v==(w.val i).val) := by
  exact read_label (table g cyclic) ((domainCodec g cyclic).encode w) i v (List.mem_range.mpr h)

theorem read_real (g : WalkWords.Instance) (cyclic : Bool) (w : StructuralWord g cyclic) (i v : Fin g.n) :
    (real g cyclic i v).eval ((bits g cyclic).encode w).val=true ↔ w.val i=v.castSucc := by
  rw [real,read,beq_iff_eq]
  exact ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩

theorem read_end (g : WalkWords.Instance) (cyclic : Bool) (w : StructuralWord g cyclic)
    (i : Fin g.n) (h : minimum g cyclic≤i.val) :
    (endMark g cyclic i h).eval ((bits g cyclic).encode w).val=true ↔ ¬Present w.val i := by
  rw [endMark,read,beq_iff_eq]
  change g.n=(w.val i).val ↔ ¬(w.val i≠Fin.last g.n)
  exact ⟨fun h no => no (Fin.ext h.symm),fun no => congrArg Fin.val (Classical.byContradiction no).symm⟩

def exactlyOneRows (g : WalkWords.Instance) (cyclic : Bool) : List (List (Signed (Fin (dimension g cyclic)))) :=
  List.ofFn (fun i : Fin g.n => List.ofFn (fun j : Fin (lengths (table g cyclic) i) =>
    ⟨position (table g cyclic) i j,true⟩))

theorem onehot (g : WalkWords.Instance) (cyclic : Bool) (w : Fin (dimension g cyclic) → Bool) :
    (exactlyOneRows g cyclic).all (OneHotPrograms.good w)=true ↔ ∀ i : Fin g.n,
      PermutationMatrix.ExactlyOne (fun j => w (position (table g cyclic) i j)) := by
  have localRule (i : Fin g.n) :
      OneHotPrograms.good w (List.ofFn (fun j : Fin (lengths (table g cyclic) i) =>
        ⟨position (table g cyclic) i j,true⟩))=true ↔
        PermutationMatrix.ExactlyOne (fun j => w (position (table g cyclic) i j)) := by
    let row : List (Signed (Fin (dimension g cyclic))) := List.ofFn (fun j : Fin (lengths (table g cyclic) i) =>
      ⟨position (table g cyclic) i j,true⟩)
    have shape : row.length=lengths (table g cyclic) i := List.length_ofFn
    have each (j : Fin row.length) :
        (row.get j).eval w=w (position (table g cyclic) i (j.cast shape)) := by
      simp [row,List.get_eq_getElem,Signed.eval]
      rfl
    change OneHotPrograms.good w row=true ↔ _
    unfold OneHotPrograms.good
    rw [← TerminalOneHot.raw_valid]
    change evaluate .cnf (TerminalOneHot.directRows row) w=true ↔ _
    rw [TerminalOneHot.directRows,evaluate_substitute,PermutationMatrix.oneRows_semantics]
    change PermutationMatrix.ExactlyOne (fun j => (row.get j).eval w) ↔ _
    simp only [each]
    constructor
    · intro h
      obtain ⟨⟨a,yes⟩,unique⟩ := h
      refine ⟨⟨a.cast shape,yes⟩,?_⟩
      intro a b ha hb
      exact Fin.ext (congrArg (fun j : Fin row.length => j.val) (unique (a.cast shape.symm) (b.cast shape.symm) ha hb))
    · intro h
      obtain ⟨⟨a,yes⟩,unique⟩ := h
      exact ⟨⟨a.cast shape.symm,yes⟩,fun a b ha hb => Fin.ext
        (congrArg (fun j : Fin (lengths (table g cyclic) i) => j.val) (unique _ _ ha hb))⟩
  simp only [exactlyOneRows,List.all_eq_true]
  constructor
  · intro all i
    exact (localRule i).mp (all _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro all row seen
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp seen
    exact (localRule i).mpr (all i)

end NPFormal.WalkDomains
