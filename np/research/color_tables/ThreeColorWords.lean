import RawColorRank
import PalettePermutations
import NPFormal.CountedProjection
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ThreeColorWords

abbrev Graph := SymmetricGraphs.Instance
abbrev Color := Fin 3
abbrev Word (g : Graph) := Fin g.n → Color

instance wordDecidableEq (n : Nat) : DecidableEq (Fin n → Color) := fun f g =>
  if h : ∀ i, f i=g i then isTrue (funext h) else isFalse (fun e => h (fun i => congrFun e i))

def proper (g : Graph) (w : Word g) : Prop :=
  RawColorWords.proper g (fun i => (w i).val)

instance (g : Graph) (w : Word g) : Decidable (proper g w) := by
  unfold proper RawColorWords.proper
  infer_instance

abbrev Models (g : Graph) := {w : Word g // proper g w}

def labeled (g : Graph) : WitnessEquiv (Solutions RawColorWords.three g) (Models g) where
  encode w := ⟨fun i => ⟨w.val i,w.property.1 i⟩,w.property.2⟩
  decode w := ⟨fun i => (w.val i).val,(fun i => (w.val i).isLt),w.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem edge_ne (g : Graph) (w : Models g) (u v : Fin g.n) (different : u≠v)
    (edge : g.adjacent u v=true) : w.val u≠w.val v := by
  intro same
  have differentValue : u.val≠v.val := fun h => different (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne differentValue with order | order
  · exact w.property u v order edge (congrArg Fin.val same)
  · exact w.property v u order ((g.symmetric _ _).trans edge) (congrArg Fin.val same.symm)

def enumeration (g : Graph) :=
  FiniteModels.filterEnumeration
    ((finEnumeration (3^g.n)).map (RawColorRank.rank 3 (by decide) g.n).symm)
    (fun w => decide (proper g w))

def count (g : Graph) := (enumeration g).values.length

def rank (g : Graph) : WitnessEquiv (Fin (count g)) (Models g) :=
  (enumeration g).index.symm.trans ((WitnessEquiv.refl _).restrict _ _
    (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))

def normalize (a b : Color) : Color := ⟨(b.val+3-a.val)%3,Nat.mod_lt _ (by decide)⟩
def restore (a b : Color) : Color := ⟨(b.val+a.val)%3,Nat.mod_lt _ (by decide)⟩

theorem normalize_restore : ∀ a b : Color,normalize a (restore a b)=b := by decide +kernel
theorem restore_normalize : ∀ a b : Color,restore a (normalize a b)=b := by decide +kernel
theorem normalize_self : ∀ a : Color,normalize a a=0 := by decide +kernel
theorem restore_zero : ∀ a : Color,restore a 0=a := by decide +kernel

def binaryChoice (a : Color) : WitnessEquiv {b : Color // a≠b} Bool where
  encode b := normalize a b.val == 2
  decode bit := ⟨restore a (if bit then 2 else 1),by
    cases bit
    · exact (by decide +kernel : ∀ a : Color,a≠restore a 1) a
    · exact (by decide +kernel : ∀ a : Color,a≠restore a 2) a⟩
  decode_encode b := by
    apply Subtype.ext
    exact (by decide +kernel : ∀ a b : Color,a≠b →
      restore a (if normalize a b == 2 then 2 else 1)=b) a b.val b.property
  encode_decode bit := by
    cases bit <;> simp [normalize_restore]

def Normalized (g : Graph) := {w : Word g // proper g w ∧ PalettePermutations.growth w}

def normalizedProblem : Problem :=
  ⟨Graph,Word,fun g w => proper g w ∧ PalettePermutations.growth w⟩

def first (n : Nat) (room : 2≤n) : Fin n := ⟨0,by omega⟩
def second (n : Nat) (room : 2≤n) : Fin n := ⟨1,by omega⟩

theorem growth_iff (g : Graph) (room : 2≤g.n)
    (edge : g.adjacent (first g.n room) (second g.n room)=true)
    (w : Models g) : PalettePermutations.growth w.val ↔
      w.val (first g.n room)=0 ∧ w.val (second g.n room)=1 := by
  constructor
  · intro grows
    have zero : w.val (first g.n room)=0 := by
      apply Fin.ext
      change (w.val (first g.n room)).val=0
      apply Nat.eq_zero_of_not_pos
      intro nz
      obtain ⟨i,less,_⟩ := grows (first g.n room) 0 nz
      change i.val<0 at less
      omega
    have distinct := edge_ne g w (first g.n room) (second g.n room)
      (by intro h; have bad := congrArg Fin.val h; cases bad) edge
    have nonzero : w.val (second g.n room)≠0 := by simpa only [zero,ne_comm] using distinct
    have one : ¬1<(w.val (second g.n room)).val := by
      intro big
      obtain ⟨i,less,one⟩ := grows (second g.n room) 1 big
      have atZero : i=first g.n room := Fin.ext (by change i.val<1 at less; change i.val=0; omega)
      rw [atZero,zero] at one
      cases one
    refine ⟨zero,Fin.ext ?_⟩
    have pos : 0<(w.val (second g.n room)).val :=
      Nat.pos_of_ne_zero (fun h => nonzero (Fin.ext h))
    omega
  · rintro ⟨zero,one⟩ i c small
    by_cases hz : c.val=0
    · have value : c=0 := Fin.ext hz
      refine ⟨first g.n room,?_,zero.trans value.symm⟩
      change 0<i.val
      apply Nat.pos_of_ne_zero
      intro atZero
      have eq : i=first g.n room := Fin.ext atZero
      rw [eq,zero] at small
      omega
    · have value : c=1 := Fin.ext (by have fit := (w.val i).isLt; omega)
      refine ⟨second g.n room,?_,one.trans value.symm⟩
      change 1<i.val
      apply Nat.lt_of_not_ge
      intro early
      by_cases atZero : i.val=0
      · rw [show i=first g.n room from Fin.ext atZero,zero] at small
        omega
      · rw [show i=second g.n room from Fin.ext (by change i.val=1; omega),one,value] at small
        omega

end NPFormal.ThreeColorWords
