import ExactTwoRows
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactTwoCounter
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open FiniteRegions (card)

structure State (n : Nat) where
  dim : Nat
  script : Script n dim
  one : Signed (Fin dim)
  two : Signed (Fin dim)

def State.world {n : Nat} (s : State n) (w : Fin n → Bool) : Fin s.dim → Bool :=
  Program.eval (program s.script) w

def seed {n : Nat} (a b : Signed (Fin n)) : State n :=
  let first : Script n (n+1) := .block (.pure (.nil n)) (BooleanCells.disj a b)
  ⟨_,.block first (BooleanCells.conj (signedInput a) (signedInput b)),
    signedInput (helper n 1 0),helper (n+1) 1 0⟩

def addTwo {n : Nat} (s : State n) (x : Signed (Fin n)) : State n :=
  let incoming := liftLiteral s.script x
  let guarded : Script n s.dim := .constrain s.script [[s.two.neg,incoming.neg]]
  let pair := BooleanCells.conj s.one incoming
  let next := BooleanCells.disj (signedInput s.two) (helper s.dim 1 0)
  ⟨_,.block (.block guarded pair) next,signedInput (signedInput s.one),helper (s.dim+1) 1 0⟩

def addOne {n : Nat} (s : State n) (x : Signed (Fin n)) : State n :=
  let or := BooleanCells.disj s.one (liftLiteral s.script x)
  ⟨_,.block s.script or,helper s.dim 1 0,signedInput s.two⟩

def force {n : Nat} (s : State n) : PrefixClauses.Result n :=
  ⟨s.dim,.constrain s.script [[s.two]]⟩

def finish {n : Nat} (s : State n) : List (Signed (Fin n)) → PrefixClauses.Result n
  | [] => force s
  | [x] => force (addTwo s x)
  | x::y::ys => finish (addOne (addTwo s x) x) (y::ys)

def compile {n : Nat} (args : List (Signed (Fin n))) : PrefixClauses.Result n :=
  match args with
  | [] | [_] => ⟨n,.constrain (.pure (.nil n)) [[]]⟩
  | [a,b] => ⟨n,.constrain (.pure (.nil n)) [[a],[b]]⟩
  | a::b::c::rest => finish (seed a b) (c::rest)

theorem seed_values {n : Nat} (a b : Signed (Fin n)) (w : Fin n → Bool) :
    let s := seed a b
    valid s.script w=true ∧ s.one.eval (s.world w)=(a.eval w || b.eval w) ∧
      s.two.eval (s.world w)=(a.eval w && b.eval w) := by
  simp [seed,State.world,program,Program.eval,BooleanCells.disj,BooleanCells.conj,BooleanCells.values]
  rfl

theorem addTwo_values {n : Nat} (s : State n) (x : Signed (Fin n)) (w : Fin n → Bool) :
    let r := addTwo s x
    valid r.script w=(valid s.script w && !(s.two.eval (s.world w) && x.eval w)) ∧
      r.one.eval (r.world w)=s.one.eval (s.world w) ∧
      r.two.eval (r.world w)=(s.two.eval (s.world w) || (s.one.eval (s.world w) && x.eval w)) := by
  simp [addTwo,State.world,program,Program.eval,BooleanCells.disj,BooleanCells.conj,BooleanCells.values,
    evaluate,rowTruth,Bool.not_and]

theorem addOne_values {n : Nat} (s : State n) (x : Signed (Fin n)) (w : Fin n → Bool) :
    let r := addOne s x
    valid r.script w=valid s.script w ∧ r.one.eval (r.world w)=(s.one.eval (s.world w) || x.eval w) ∧
      r.two.eval (r.world w)=s.two.eval (s.world w) := by
  simp [addOne,State.world,program,Program.eval,BooleanCells.disj,BooleanCells.values]

structure Values {n : Nat} (s : State n) (w : Fin n → Bool) (k : Nat) : Prop where
  good : valid s.script w=decide (k≤2)
  one : s.one.eval (s.world w)=decide (1≤k)
  two : s.two.eval (s.world w)=decide (2≤k)

theorem seed_count {n : Nat} (a b : Signed (Fin n)) (w : Fin n → Bool) :
    Values (seed a b) w (card [a,b] (fun l => l.eval w)) := by
  have facts := seed_values a b w
  cases av : a.eval w <;> cases bv : b.eval w <;>
    exact ⟨by simpa [card,av,bv] using facts.1,by simpa [card,av,bv] using facts.2.1,
      by simpa [card,av,bv] using facts.2.2⟩

theorem addTwo_count {n : Nat} (s : State n) (x : Signed (Fin n)) (w : Fin n → Bool) (k : Nat)
    (prior : Values s w k) :
    let newCount := k+FiniteRegions.indicator (x.eval w)
    let r := addTwo s x
    valid r.script w=decide (newCount≤2) ∧ r.two.eval (r.world w)=decide (2≤newCount) := by
  have h := addTwo_values s x w
  simp only [prior.good,prior.one,prior.two] at h
  constructor
  · rw [h.1]
    apply Bool.eq_iff_iff.mpr
    cases x.eval w <;> simp [FiniteRegions.indicator,Bool.and_eq_true] <;> omega
  · rw [h.2.2]
    apply Bool.eq_iff_iff.mpr
    cases x.eval w <;> simp [FiniteRegions.indicator,Bool.or_eq_true,Bool.and_eq_true] <;> omega

theorem extend_count {n : Nat} (s : State n) (x : Signed (Fin n)) (w : Fin n → Bool) (k : Nat)
    (prior : Values s w k) :
    Values (addOne (addTwo s x) x) w (k+FiniteRegions.indicator (x.eval w)) := by
  have changes := addOne_values (addTwo s x) x w
  have count := addTwo_count s x w k prior
  refine ⟨changes.1.trans count.1,?_,changes.2.2.trans count.2⟩
  rw [changes.2.1,(addTwo_values s x w).2.1,prior.one]
  apply Bool.eq_iff_iff.mpr
  cases x.eval w <;> simp [FiniteRegions.indicator,Bool.or_eq_true] <;> omega

theorem force_valid {n : Nat} (s : State n) (w : Fin n → Bool) :
    valid (force s).script w=(valid s.script w && s.two.eval (s.world w)) := by
  simp [force,State.world,evaluate,rowTruth]

theorem two_only (k : Nat) : (decide (k≤2) && decide (2≤k))=decide (k=2) := by
  by_cases eq : k=2
  · subst k
    rfl
  · by_cases low : k≤2
    · have below : ¬2≤k := by omega
      simp [low,below,eq]
    · simp [low,eq]

theorem finish_valid {n : Nat} (s : State n) (args : List (Signed (Fin n))) (w : Fin n → Bool)
    (k : Nat) (prior : Values s w k) :
    valid (finish s args).script w=decide (k+card args (fun l => l.eval w)=2) := by
  induction args generalizing s k with
  | nil =>
    rw [finish,force_valid,prior.good,prior.two]
    exact two_only k
  | cons x rest ih =>
    have count :
        card (x::rest) (fun l => l.eval w)=FiniteRegions.indicator (x.eval w)+card rest (fun l => l.eval w) := by
      cases hits : x.eval w <;> simp [card,FiniteRegions.indicator,hits,Nat.add_comm]
    cases rest with
    | nil =>
      have h := addTwo_count s x w k prior
      rw [finish,force_valid,h.1,h.2,count]
      exact two_only (k+FiniteRegions.indicator (x.eval w))
    | cons y ys =>
      rw [finish,ih _ _ (extend_count s x w k prior),count,Nat.add_assoc]

theorem valid_count {n : Nat} (args : List (Signed (Fin n))) (w : Fin n → Bool) :
    valid (compile args).script w=decide (card args (fun l => l.eval w)=2) := by
  cases args with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => cases x : a.eval w <;> simp [compile,card,x,valid,program,guards,Program.eval,evaluate,rowTruth]
    | cons b tail =>
      cases tail with
      | nil =>
        cases av : a.eval w <;> cases bv : b.eval w <;>
          simp [compile,card,av,bv,valid,program,guards,Program.eval,evaluate,rowTruth]
      | cons c tail =>
        rw [compile,finish_valid _ _ w _ (seed_count a b w)]
        have part : card ([a,b]++c::tail) (fun l => l.eval w)=
            card [a,b] (fun l => l.eval w)+card (c::tail) (fun l => l.eval w) := by
          unfold card
          rw [List.filter_append,List.length_append]
        rw [← part]
        rfl

end NPFormal.ExactTwoCounter
