import ThreeColorExtension
import NPFormal.SupportCompression
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.FiveCycleColorTape
open ThreeColorWords ThreeColorExtension

def cycle : Graph where
  n := 5
  adjacent u v :=
    ([(0,1),(0,4),(1,2),(2,3),(3,4)] : List (Nat × Nat)).contains
      (min u.val v.val,max u.val v.val)
  symmetric _ _ := by rw [Nat.min_comm,Nat.max_comm]

theorem cycle_count : count cycle=30 := by decide +kernel
theorem cycle_edges : (edges cycle).length=5 := by decide +kernel

def layout : (b : Nat) → {g : Graph // g.n=5+b}
  | 0 => ⟨cycle,rfl⟩
  | b+1 =>
    let g := layout b
    ⟨append g.val (some ⟨0,by rw [g.property]; omega⟩),by
      change g.val.n+1=5+(b+1)
      rw [g.property]
      omega⟩

abbrev tape (b : Nat) : Graph := (layout b).val

theorem order (b : Nat) : (tape b).n=5+b := (layout b).property

theorem tape_edges (b : Nat) : (edges (tape b)).length=5+b := by
  induction b with
  | zero => exact cycle_edges
  | succ b ih =>
    change (edges (append (tape b) (some ⟨0,_⟩))).length=5+(b+1)
    rw [edge_count,ih]
    rfl

theorem room (b : Nat) : 2≤(tape b).n := by rw [order]; omega

theorem append_first (g : Graph) (p : Option (Fin g.n)) (h : 2≤g.n) :
    (append g p).adjacent (first _ (by change 2≤g.n+1; omega)) (second _ (by change 2≤g.n+1; omega))=
      g.adjacent (first _ h) (second _ h) := by
  change (append g p).adjacent (first g.n h).castSucc (second g.n h).castSucc=_
  simp [append,extensionAdj]

theorem first_edge (b : Nat) : (tape b).adjacent (first _ (room b)) (second _ (room b))=true := by
  induction b with
  | zero => decide +kernel
  | succ b ih =>
    exact (append_first (tape b) (some ⟨0,by rw [order]; omega⟩) (room b)).trans ih

def addDigit {A B : Type} {q d : Nat} (positive : 0<d) (core : WitnessEquiv (Fin q) A)
    (extension : WitnessEquiv B (A × Fin d)) : WitnessEquiv (Fin (q*d)) B :=
  (WitnessEquiv.finProduct q d positive).symm.trans
    ((core.product (WitnessEquiv.refl _)).trans extension.symm)

def rawRank : (b : Nat) → WitnessEquiv (Fin (30*2^b)) (Models (tape b))
  | 0 => (WitnessEquiv.finCast (show 30*2^0=count cycle by rw [cycle_count])).trans (rank cycle)
  | b+1 =>
    (WitnessEquiv.finCast (by rw [Nat.pow_succ,Nat.mul_assoc])).trans
      (addDigit (by decide : 0<2) (rawRank b)
        ((leaf (tape b) ⟨0,by rw [order]; omega⟩).trans
          ((WitnessEquiv.refl _).product WitnessEquiv.boolFin)))

def atFirst (g : Graph) (h : 2≤g.n) (w : Word g) : Prop :=
  w (first _ h)=0 ∧ w (second _ h)=1

instance (g : Graph) (h : 2≤g.n) (w : Word g) : Decidable (atFirst g h w) := by
  unfold atFirst
  infer_instance

abbrev Pinned (g : Graph) (h : 2≤g.n) := {w : Models g // atFirst g h w.val}

def pinnedNormalized (g : Graph) (h : 2≤g.n)
    (edge : g.adjacent (first _ h) (second _ h)=true) :
    WitnessEquiv (Pinned g h) (Solutions normalizedProblem g) where
  encode w := ⟨w.val.val,w.val.property,(growth_iff g h edge w.val).mpr w.property⟩
  decode w := ⟨⟨w.val,w.property.1⟩,
    (growth_iff g h edge ⟨w.val,w.property.1⟩).mp w.property.2⟩
  encode_decode _ := rfl
  decode_encode _ := rfl

def pinnedExtension {A : Type} (g : Graph) (p : Option (Fin g.n)) (h : 2≤g.n)
    (e : WitnessEquiv (Models (append g p)) (Models g × A))
    (keeps : ∀ w i, (e.encode w).1.val i=w.val i.castSucc) :
    WitnessEquiv (Pinned (append g p) (by change 2≤g.n+1; omega)) (Pinned g h × A) :=
  (e.restrict _ (fun w => atFirst g h w.1.val) (fun w => by
    unfold atFirst
    rw [keeps,keeps]
    rfl)).trans (SupportCompression.peel (fun w : Models g => atFirst g h w.val))

def pinnedLeaf (g : Graph) (p : Fin g.n) (h : 2≤g.n) :
    WitnessEquiv (Pinned (append g (some p)) (by change 2≤g.n+1; omega)) (Pinned g h × Bool) :=
  pinnedExtension g (some p) h (leaf g p) (fun _ _ => rfl)

def pinnedIsolate (g : Graph) (h : 2≤g.n) :
    WitnessEquiv (Pinned (append g none) (by change 2≤g.n+1; omega)) (Pinned g h × Color) :=
  pinnedExtension g none h (isolate g) (fun _ _ => rfl)

def pinnedCycleEnumeration : Enumeration (Pinned cycle (by decide)) :=
  let e := (enumeration cycle).map ((WitnessEquiv.refl _).restrict _ _
    (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))
  (FiniteModels.filterEnumeration e (fun w => decide (atFirst cycle (by decide) w.val))).map
    ((WitnessEquiv.refl _).restrict _ _ (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))

theorem pinnedCycle_count : pinnedCycleEnumeration.values.length=5 := by decide +kernel

def pinRank : (b : Nat) → WitnessEquiv (Fin (5*2^b)) (Pinned (tape b) (room b))
  | 0 => (WitnessEquiv.finCast pinnedCycle_count.symm).trans pinnedCycleEnumeration.index.symm
  | b+1 =>
    (WitnessEquiv.finCast (by rw [Nat.pow_succ,Nat.mul_assoc])).trans
      (addDigit (by decide : 0<2) (pinRank b)
        ((pinnedLeaf (tape b) ⟨0,by rw [order]; omega⟩ (room b)).trans
          ((WitnessEquiv.refl _).product WitnessEquiv.boolFin)))

end NPFormal.FiveCycleColorTape
