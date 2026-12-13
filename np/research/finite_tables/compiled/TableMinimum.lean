import TableCosts
import ChoiceUnit
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace ClauseTables
open NPFormal FiniteDomainTables FirstTrueStar

open FiniteRegions

variable {d q : Nat}

def PositiveWord (d : Nat) := {w : Fin d → Bool // ∃ i,w i=true}

/-- Local support and exclusion. No upper bound on the number of extensions. -/
def Sound (r : Star d) := (∀ l,¬ accepts r (fun _ => false) l) ∧
  ∀ w : PositiveWord d, Nonempty (Fiber r w.val)

def Enough (r : Star d) (q : Nat) := ∀ w : PositiveWord d,
  ∃ e : Fin q → Fiber r w.val, Function.Injective e

theorem lower (r : Star d) (pos : 0<q) (ok : Sound r) (many : Enough r q) :
    d*q≤r.labels ∧ q*cost d≤(entries r).length := by
  let one (i : Fin d) : PositiveWord d := ⟨singleton i,i,by simp [FirstTrueStar.singleton]⟩
  let two (i : StrictPair d) : PositiveWord d :=
    ⟨pairWord i.val.1 i.val.2,i.val.1,by simp [pairWord]⟩
  let f := fun i => Classical.choose (many (one i))
  have inj := fun i => Classical.choose_spec (many (one i))
  refine ⟨?_,arbitrary_tuple_minimum r q ok.1 f inj
    (fun p => Classical.choose (many (two p))) (fun p => Classical.choose_spec (many (two p)))⟩
  let e := WitnessEquiv.finProduct d q pos
  let pack := fun x : Fin d × Fin q => (f x.1 x.2).val
  have simple : Function.Injective pack := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change (f i u).val=(f j v).val at h
    have same := shared_label r ok.1 i j _ (f i u).property (by rw [h]; exact (f j v).property)
    subst j
    exact Prod.ext rfl (inj i (Subtype.ext h))
  exact finite_injection (fun t => pack (e.decode t)) (fun _ _ h => e.symm.encode_injective (simple h))

theorem enoughOne (r : Star d) (h : Sound r) : Enough r 1 := fun w =>
  ⟨fun _ => Classical.choice (h.2 w),fun i j _ => Fin.ext (by omega)⟩

theorem different {A : Type} (x y : A) (h : x≠y) :
    ∃ e : Fin 2 → A,Function.Injective e := by
  refine ⟨fun i => if i.val=0 then x else y,?_⟩
  intro i j eq
  dsimp only at eq
  split at eq <;> split at eq <;> first | contradiction | exact Fin.ext (by omega) | exact (h eq.symm).elim

variable {p : CNF} {c : Nat}
abbrev Rival (p : CNF) (c : Nat) := (i : Idx p c) → Star (width p c i)
variable (r : Rival p c)

def Supports : Prop := ∀ i,Sound (r i)

/-- The product must give at least two lifts on every independently chosen
    collection of positive local words, even when words share source ports. -/
def Multiple : Prop := ∀ w : (i : Idx p c) → PositiveWord (width p c i),
  ∃ x y : (i : Idx p c) → Fiber (r i) (w i).val,x≠y

theorem strictBlock (mult : Multiple r) : ∃ i,Enough (r i) 2 := by
  classical
  apply Classical.byContradiction
  intro no
  have bad (i : Idx p c) : ∃ w : PositiveWord (width p c i),
      ∀ x y : Fiber (r i) w.val,x=y := by
    apply Classical.byContradiction
    intro h
    apply no
    refine ⟨i,fun w => ?_⟩
    apply Classical.byContradiction
    intro nn
    exact h ⟨w,fun x y => Classical.byContradiction fun ne => nn (different x y ne)⟩
  obtain ⟨x,y,ne⟩ := mult (fun i => Classical.choose (bad i))
  exact ne (funext fun i => Classical.choose_spec (bad i) (x i) (y i))

noncomputable def competitor (b : Nat) :=
  shape p c b (sum fun i => (r i).labels) (sum fun i => (entries (r i)).length)

theorem monotone {b B h H t T : Nat} (vars : b≤B) (labels : h≤H) (rows : t≤T) :
    (shape p c b h t).le (shape p c B H T) := by
  simp only [Size.le,shape]
  omega

theorem general (a : Plan p c) (ok : Supports r)
    (many : ∀ i,Enough (r i) (a.copies i)) :
    (measure a.emit).le (competitor r a.free) := by
  rw [Plan.measured]
  have h := fun i => lower (r i) (a.pos i) (ok i) (many i)
  exact monotone (Nat.le_refl _) (mass_le _ _ _ (fun i _ => (h i).1))
    (mass_le _ _ _ (fun i _ => (h i).2))

def baseline (p : CNF) (c b : Nat) : Plan p c := ⟨b,fun _ => 1,fun _ => Nat.zero_lt_one⟩

def twice (p : CNF) (c : Nat) (u : Idx p c) : Plan p c :=
  ⟨0,SubsetChoices.multiplicity u,SubsetChoices.multPos u⟩

theorem baseMinimum (ok : Supports r) {b B : Nat} (h : b≤B) :
    (measure (baseline p c b).emit).le (competitor r B) := by
  have g := general r (baseline p c b) ok (fun i => enoughOne _ (ok i))
  rw [Plan.measured] at g ⊢
  simp only [model,competitor,Size.le,shape,baseline] at g ⊢
  omega

theorem boost {n : Nat} (u : Fin n) (f : Fin n → Nat) :
    sum (fun i => f i*SubsetChoices.multiplicity u i)=sum f+f u := by
  have v (i : Fin n) : f i*SubsetChoices.multiplicity u i=f i+(if u=i then f i else 0) := by
    unfold SubsetChoices.multiplicity
    split <;> simp [Nat.mul_two]
  change mass _ _=mass _ _+_
  rw [mass_congr _ _ _ v,mass_add,SubsetChoices.blockMass]

abbrev totalRows (p : CNF) (c : Nat) := sum (fun i => cost (width p c i))

theorem boostSize (u : Idx p c) :
    measure (twice p c u).emit=shape p c 0 (sum (width p c)+width p c u)
      (totalRows p c+cost (width p c u)) := by
  rw [Plan.measured]
  unfold model twice
  simp only [boost]
  rw [← boost u (fun i => cost (width p c i))]
  simp only [Nat.mul_comm]

end ClauseTables
