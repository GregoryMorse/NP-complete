import WalkPadding
import RegisteredLongestPath
import SpanningLongestCycle
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkWords
open WalkPadding

abbrev Instance := SpanningLongestPath.Instance

def problem (cyclic : Bool) : Problem := if cyclic then SpanningLongestCycle.problem else RegisteredLongestPath.problem

def minimum (g : Instance) (cyclic : Bool) : Nat := max (if cyclic then 3 else 1) g.minimum
def first (cyclic : Bool) : Nat := if cyclic then 1 else 0
def orientationLength (cyclic : Bool) : Nat := if cyclic then 3 else 2

structure Rules (g : Instance) (cyclic : Bool) (w : Walk g.n) : Prop where
  simple : SpanningLongestPath.Simple w.2
  steps : SpanningLongestPath.Consecutive g.adjacent w.2
  order : ∀ i j, i.val=first cyclic → j.val+1=w.1 → orientationLength cyclic≤w.1 → (w.2 i).val<(w.2 j).val
  root : cyclic=true → ∀ i j, i.val=0 → (w.2 i).val≤(w.2 j).val
  close : cyclic=true → ∀ i j, i.val=0 → j.val+1=w.1 → g.adjacent (w.2 j) (w.2 i)=true

def boundedProblem (cyclic : Bool) : Problem where
  Instance := Instance
  Witness g := Walk g.n
  valid g w := (minimum g cyclic≤w.1 ∧ w.1≤g.n) ∧ Rules g cyclic w

theorem root_iff (g : Instance) (w : Walk g.n) (large : 3≤w.1) :
    SpanningLongestCycle.canonical large w.2 ↔
      (∀ i j : Fin w.1,i.val=0 → (w.2 i).val≤(w.2 j).val) ∧
      (∀ i j : Fin w.1,i.val=1 → j.val+1=w.1 → 3≤w.1 → (w.2 i).val<(w.2 j).val) := by
  let a := HamiltonianMatrix.zero w.1 (by omega)
  let b := HamiltonianMatrix.first w.1 (by omega)
  let c := HamiltonianMatrix.last w.1 (by omega)
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i j zero
      have eq : i=a := Fin.ext zero
      exact Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (w.2 x).val) eq)) (h.1 j)
    · intro i j one endAt _
      have eq : i=b := Fin.ext one
      have rev : c=j := Fin.ext (by change w.1-1=j.val; omega)
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (fun x => (w.2 x).val) eq))
        (Nat.lt_of_lt_of_le h.2 (Nat.le_of_eq (congrArg (fun x => (w.2 x).val) rev)))
  · rintro ⟨small,order⟩
    exact ⟨fun i => small a i rfl,order b c rfl (by change w.1-1+1=w.1; omega) large⟩

theorem close_iff (g : Instance) (w : Walk g.n) (large : 3≤w.1) :
    SpanningLongestCycle.around g.adjacent w.2 ↔ SpanningLongestPath.Consecutive g.adjacent w.2 ∧
      ∀ i j : Fin w.1,i.val=0 → j.val+1=w.1 → g.adjacent (w.2 j) (w.2 i)=true := by
  rw [SpanningLongestCycle.around_iff large]
  apply and_congr_right
  intro _
  let a := HamiltonianMatrix.zero w.1 (by omega)
  let b := HamiltonianMatrix.last w.1 (by omega)
  constructor
  · intro edge i j zero endAt
    have eq : i=a := Fin.ext zero
    have endEq : j=b := Fin.ext (by change j.val=w.1-1; omega)
    subst i
    subst j
    exact edge
  · intro h
    exact h a b rfl (by change w.1-1+1=w.1; omega)

def sourcePath : ParsimoniousReduction RegisteredLongestPath.problem (boundedProblem false) where
  map g := g
  witnesses g := (WitnessEquiv.refl (Walk g.n)).restrict _ _ (by
    intro w
    change (g.minimum≤w.1 ∧ w.1≤g.n ∧ SpanningLongestPath.Simple w.2 ∧
      SpanningLongestPath.Consecutive g.adjacent w.2 ∧ SpanningLongestPath.Forward w.2) ∧ 0<w.1 ↔
      (minimum g false≤w.1 ∧ w.1≤g.n) ∧ Rules g false w
    constructor
    · rintro ⟨⟨low,high,simple,adj,forward⟩,positive⟩
      exact ⟨⟨Nat.max_le.mpr ⟨positive,low⟩,high⟩,
        ⟨simple,adj,forward,fun bad => Bool.noConfusion bad,fun bad => Bool.noConfusion bad⟩⟩
    · rintro ⟨⟨low,high⟩,v⟩
      exact ⟨⟨Nat.le_trans (Nat.le_max_right _ _) low,high,v.simple,v.steps,v.order⟩,
        Nat.le_trans (Nat.le_max_left _ _) low⟩)

def sourceCycle : ParsimoniousReduction SpanningLongestCycle.problem (boundedProblem true) where
  map g := g
  witnesses g := (WitnessEquiv.refl (Walk g.n)).restrict _ _ (by
    intro w
    change (∃ h : 3≤w.1, g.minimum≤w.1 ∧ w.1≤g.n ∧ SpanningLongestPath.Simple w.2 ∧
      SpanningLongestCycle.around g.adjacent w.2 ∧ SpanningLongestCycle.canonical h w.2) ↔
      (minimum g true≤w.1 ∧ w.1≤g.n) ∧ Rules g true w
    constructor
    · rintro ⟨large,low,high,simple,adj,canonical⟩
      have ⟨root,order⟩ := (root_iff g w large).mp canonical
      have ⟨linear,close⟩ := (close_iff g w large).mp adj
      exact ⟨⟨Nat.max_le.mpr ⟨large,low⟩,high⟩,⟨simple,linear,order,fun _ => root,fun _ => close⟩⟩
    · rintro ⟨⟨low,high⟩,v⟩
      have large : 3≤w.1 := Nat.le_trans (Nat.le_max_left _ _) low
      exact ⟨large,Nat.le_trans (Nat.le_max_right _ _) low,high,v.simple,
        (close_iff g w large).mpr ⟨v.steps,v.close rfl⟩,(root_iff g w large).mpr ⟨v.root rfl,v.order⟩⟩)

structure PaddedRules (g : Instance) (cyclic : Bool) (w : Word g.n) : Prop where
  simple : ∀ i j, i.val<j.val → Present w i → Present w j → w i≠w j
  steps : ∀ i j, j.val=i.val+1 → ∀ (a : Present w i) (b : Present w j),g.adjacent (get w i a) (get w j b)=true
  order : ∀ i j, i.val=first cyclic → Terminal w j → orientationLength cyclic≤j.val+1 → Present w i → (w i).val<(w j).val
  root : cyclic=true → ∀ i j, i.val=0 → Present w i → Present w j → (w i).val≤(w j).val
  close : cyclic=true → ∀ i j, i.val=0 → (endAt : Terminal w j) → (a : Present w i) →
    g.adjacent (get w j endAt.1) (get w i a)=true

theorem pad_get {n : Nat} (w : Walk n) (i : Fin n) (early : i.val<w.1) :
    get (pad w) i ((pad_present w i).mpr early)=w.2 ⟨i.val,early⟩ := by
  apply Fin.ext
  simp [WalkPadding.get,pad,early]

theorem pad_terminal {n : Nat} (w : Walk n) (fits : w.1≤n) (i : Fin n) :
    Terminal (pad w) i ↔ i.val+1=w.1 := by
  rw [terminal_iff _ (pad_nogap w),cutoff_unique (pad w) (pad_nogap w) w.1 fits (pad_present w)]

theorem pad_rules (g : Instance) (cyclic : Bool) (w : Walk g.n) (fits : w.1≤g.n) :
    Rules g cyclic w ↔ PaddedRules g cyclic (pad w) := by
  have translate (i : Fin g.n) (live : Present (pad w) i) :
      (w.2 ⟨i.val,(pad_present w i).mp live⟩).castSucc=pad w i := by
    simpa only [pad_get w i ((pad_present w i).mp live)] using get_value (pad w) i live
  constructor
  · intro p
    constructor
    · intro i j less a b eq
      have both := (translate i a).trans (eq.trans (translate j b).symm)
      have used := p.simple ⟨i.val,(pad_present w i).mp a⟩ ⟨j.val,(pad_present w j).mp b⟩
        (Fin.ext (congrArg (fun t : Fin (g.n+1) => t.val) both))
      have := congrArg Fin.val used
      simp only [Fin.val_mk] at this
      omega
    · intro i j next a b
      rw [pad_get w i ((pad_present w i).mp a),pad_get w j ((pad_present w j).mp b)]
      exact p.steps _ _ next
    · intro i j first terminal large a
      have size := (pad_terminal w fits j).mp terminal
      have check := p.order ⟨i.val,(pad_present w i).mp a⟩ ⟨j.val,(pad_present w j).mp terminal.1⟩ first size
        (size ▸ large)
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg Fin.val (translate i a).symm))
        (Nat.lt_of_lt_of_le check (Nat.le_of_eq (congrArg Fin.val (translate j terminal.1))))
    · intro cycle i j zero a b
      have check := p.root cycle ⟨i.val,(pad_present w i).mp a⟩ ⟨j.val,(pad_present w j).mp b⟩ zero
      exact Nat.le_trans (Nat.le_of_eq (congrArg Fin.val (translate i a).symm))
        (Nat.le_trans check (Nat.le_of_eq (congrArg Fin.val (translate j b))))
    · intro cycle i j zero terminal a
      have size := (pad_terminal w fits j).mp terminal
      rw [pad_get w j ((pad_present w j).mp terminal.1),pad_get w i ((pad_present w i).mp a)]
      exact p.close cycle _ _ zero size
  · intro p
    have ready (i : Fin w.1) : Present (pad w) (i.castLE fits) := (pad_present w _).mpr i.isLt
    have reads (i : Fin w.1) : pad w (i.castLE fits)=(w.2 i).castSucc := (translate _ (ready i)).symm
    have readVertex (i : Fin w.1) (p : Present (pad w) (i.castLE fits)) :
        get (pad w) (i.castLE fits) p=w.2 i :=
      (pad_get w (i.castLE fits) i.isLt).trans (congrArg w.2 (Fin.ext rfl))
    constructor
    · intro i j same
      have eq : pad w (i.castLE fits)=pad w (j.castLE fits) := by rw [reads,reads,same]
      apply Fin.ext
      by_cases forward : i.val<j.val
      · exact False.elim (p.simple (i.castLE fits) (j.castLE fits) forward (ready i) (ready j) eq)
      · by_cases backward : j.val<i.val
        · exact False.elim (p.simple (j.castLE fits) (i.castLE fits) backward (ready j) (ready i) eq.symm)
        · omega
    · intro i j next
      have edge := p.steps (i.castLE fits) (j.castLE fits) next (ready i) (ready j)
      simpa only [readVertex] using edge
    · intro i j f endAt large
      have terminal := (pad_terminal w fits (j.castLE fits)).mpr endAt
      have check := p.order (i.castLE fits) (j.castLE fits) f terminal (endAt.symm ▸ large) (ready i)
      simpa only [reads,Fin.val_castSucc] using check
    · intro cyc i j f
      have check := p.root cyc (i.castLE fits) (j.castLE fits) f (ready i) (ready j)
      simpa only [reads,Fin.val_castSucc] using check
    · intro cyc i j f endAt
      have terminal := (pad_terminal w fits (j.castLE fits)).mpr endAt
      have edge := p.close cyc (i.castLE fits) (j.castLE fits) f terminal (ready i)
      simpa only [readVertex] using edge

def NestedSource (g : Instance) (cyclic : Bool) :=
  {w : {w : Walk g.n // minimum g cyclic≤w.1 ∧ w.1≤g.n} // Rules g cyclic w.val}

def NestedPad (g : Instance) (cyclic : Bool) :=
  {w : {w : Word g.n // NoGap w ∧ ∀ i : Fin g.n,i.val<minimum g cyclic → Present w i} // PaddedRules g cyclic w.val}

def nested (g : Instance) (cyclic : Bool) : WitnessEquiv (Solutions (boundedProblem cyclic) g) (NestedSource g cyclic) where
  encode w := ⟨⟨w.val,w.property.1⟩,w.property.2⟩
  decode w := ⟨w.val.val,w.val.property,w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def padded (g : Instance) (cyclic : Bool) (fits : minimum g cyclic≤g.n) :
    WitnessEquiv (Solutions (boundedProblem cyclic) g) (NestedPad g cyclic) :=
  (nested g cyclic).trans ((codec g.n (minimum g cyclic) fits).restrict _ _
    (fun w => pad_rules g cyclic w.val w.property.2))

end NPFormal.WalkWords
