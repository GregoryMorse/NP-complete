import NPFormal.Numeric.NumericRoutes
import NPFormal.TypedCNF
import Init.Data.List.Sort.Lemmas

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TripleBridge

structure Triple (n : Nat) where
  first : Literal n
  second : Literal n
  third : Literal n

def Triple.literals {n : Nat} (t : Triple n) := [t.first, t.second, t.third]

structure Input where
  n : Nat
  tape : List (Triple n)

inductive Kind
  | exactOne | positiveExactOne | nae | positiveNae | normalizedNae | normalizedPositiveNae
  deriving DecidableEq

def Kind.exact : Kind → Bool
  | .exactOne | .positiveExactOne => true
  | _ => false

def Kind.positive : Kind → Bool
  | .positiveExactOne | .positiveNae | .normalizedPositiveNae => true
  | _ => false

def Kind.normalized : Kind → Bool
  | .normalizedNae | .normalizedPositiveNae => true
  | _ => false

def Kind.wellFormed (kind : Kind) (p : Input) : Bool :=
  !kind.positive || p.tape.all fun t =>
    t.literals.all Literal.positive &&
      (kind.exact || decide (t.first.index ≠ t.second.index ∧
        t.first.index ≠ t.third.index ∧ t.second.index ≠ t.third.index))

def truth (exact a b c : Bool) : Bool :=
  let total := FiniteRegions.indicator a + FiniteRegions.indicator b + FiniteRegions.indicator c
  if exact then decide (total = 1) else decide (0 < total ∧ total < 3)

def holds {n : Nat} (exact : Bool) (w : Fin n → Bool) (t : Triple n) : Bool :=
  truth exact (t.first.eval w) (t.second.eval w) (t.third.eval w)

def pin (n : Nat) (normalized : Bool) : List (List (Literal n)) :=
  if h : 0 < n then if normalized then [[⟨⟨0,h⟩,false⟩]] else [] else []

def satisfied (n : Nat) (w : Fin n → Bool) (tape : List (List (Literal n))) : Bool :=
  tape.all (fun c => c.any (fun l => l.eval w))

def accepts (kind : Kind) (p : Input) (w : Fin p.n → Bool) : Bool :=
  p.tape.all (holds kind.exact w) && satisfied p.n w (pin p.n kind.normalized)

def sourceProblem (kind : Kind) : Problem where
  Instance := {p : Input // kind.wellFormed p = true}
  Witness p := Fin p.val.n → Bool
  valid p w := accepts kind p.val w = true

def negate {n : Nat} (a : Literal n) : Literal n := ⟨a.index,!a.positive⟩

@[simp] theorem eval_negate {n : Nat} (a : Literal n) (w : Fin n → Bool) :
    (negate a).eval w = !(a.eval w) := by
  obtain ⟨i,b⟩ := a
  cases b <;> simp [negate, Literal.eval]

def localRows {n : Nat} (exact : Bool) (t : Triple n) : List (List (Literal n)) :=
  t.literals :: if exact then
    [[negate t.first,negate t.second],[negate t.first,negate t.third],
      [negate t.second,negate t.third]]
  else [t.literals.map negate]

theorem row_semantics {n : Nat} (exact : Bool) (t : Triple n) (w : Fin n → Bool) :
    satisfied n w (localRows exact t) = holds exact w t := by
  cases exact <;> cases a : t.first.eval w <;> cases b : t.second.eval w <;>
    cases c : t.third.eval w <;>
    simp [localRows, Triple.literals, holds, truth, FiniteRegions.indicator, satisfied, a, b, c]

def live (kind : Kind) (p : Input) : CNF :=
  ⟨p.n, p.tape.flatMap (localRows kind.exact) ++ pin p.n kind.normalized⟩

theorem live_semantics (kind : Kind) (p : Input) (w : Fin p.n → Bool) :
    (live kind p).Satisfied w ↔ accepts kind p w = true := by
  apply (PalomarBridge.satisfied_iff_all (live kind p) w).trans
  change satisfied p.n w (p.tape.flatMap (localRows kind.exact) ++ pin p.n kind.normalized) = true ↔ _
  have localEq : satisfied p.n w (p.tape.flatMap (localRows kind.exact)) =
      p.tape.all (holds kind.exact w) := by
    change (p.tape.flatMap _).all _ = _
    rw [List.all_flatMap]
    congr 1
    exact funext (row_semantics kind.exact · w)
  change (p.tape.flatMap _ ++ _).all _ = true ↔ _
  rw [List.all_append]
  change (satisfied p.n w (p.tape.flatMap (localRows kind.exact)) &&
    satisfied p.n w (pin p.n kind.normalized)) = true ↔ _
  rw [localEq]
  rfl

def repeated {n : Nat} (t : Triple n) : Bool := decide (t.first = t.second ∧ t.first = t.third)

def supports : List (List Nat) :=
  [[0,1,2],[0,1,3],[0,1,4],[0,2,3],[0,2,4],[0,3,4],[1,2,3],[1,2,4],[1,3,4],[2,3,4]]

def monoSupport {n : Nat} (t : Triple n) (xs : List Nat) : Bool :=
  decide (t.first.positive = t.second.positive ∧ t.first.positive = t.third.positive) &&
  decide ((t.literals.map (fun l => l.index.val)).mergeSort = xs)

def fiveGuard (p : Input) : Bool :=
  decide (5 ≤ p.n) && supports.all (fun xs => p.tape.any (fun t => monoSupport t xs))

def zeroGuard (kind : Kind) (p : Input) : Bool :=
  p.tape.any repeated || (!kind.exact && fiveGuard p)

private theorem repeated_false {n : Nat} (exact : Bool) (w : Fin n → Bool) (t : Triple n)
    (bad : repeated t = true) : holds exact w t = false := by
  obtain ⟨b, c⟩ := of_decide_eq_true bad
  unfold holds
  rw [← b, ← c]
  cases exact <;> cases h : t.first.eval w <;> simp [truth, FiniteRegions.indicator, h]

private def monoCase (bits : Nat → Bool) (xs : List Nat) : Bool :=
  xs.all bits || xs.all (fun i => !(bits i))

private theorem on_five (a b c d e : Bool) :
    supports.any (monoCase (fun i => [a,b,c,d,e][i]?.getD false)) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem monochromatic (bits : Nat → Bool) :
    ∃ xs ∈ supports, ∃ value : Bool, ∀ i ∈ xs, bits i = value := by
  let vals := [bits 0,bits 1,bits 2,bits 3,bits 4]
  obtain ⟨xs, listed, passes⟩ := List.any_eq_true.mp (on_five (bits 0) (bits 1) (bits 2) (bits 3) (bits 4))
  have limit : ∀ i ∈ xs, i < 5 := by
    have h : ∀ s ∈ supports, (s.all fun i => i < 5) = true := by decide
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp (h xs listed) i hi)
  have lookup : ∀ i ∈ xs, vals[i]?.getD false = bits i := by
    intro i hi
    have bound := limit i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> rfl
  change monoCase (fun i => vals[i]?.getD false) xs = true at passes
  rcases Bool.or_eq_true_iff.mp passes with a | b
  · exact ⟨xs, listed, true, fun i h => (lookup i h).symm.trans (List.all_eq_true.mp a i h)⟩
  · refine ⟨xs, listed, false, fun i h => ?_⟩
    have on := List.all_eq_true.mp b i h
    change !vals[i]?.getD false = true at on
    rw [lookup i h] at on
    simpa using on

private theorem monoSupport_false {n : Nat} (t : Triple n) (w : Fin n → Bool)
    (xs : List Nat) (found : monoSupport t xs = true) (bits : Nat → Bool)
    (refines : ∀ i : Fin n, bits i.val = w i) (value : Bool)
    (all : ∀ i ∈ xs, bits i = value) : holds false w t = false := by
  obtain ⟨signs, shape⟩ := Bool.and_eq_true_iff.mp found
  have signs : t.first.positive = t.second.positive ∧ t.first.positive = t.third.positive :=
    of_decide_eq_true signs
  have shape : (t.literals.map (fun l => l.index.val)).mergeSort = xs := of_decide_eq_true shape
  have bit (a : Literal n) (seen : a ∈ t.literals) : w a.index = value := by
    have mem : a.index.val ∈ xs := by rw [← shape]; exact List.mem_mergeSort.mpr (List.mem_map.mpr ⟨a,seen,rfl⟩)
    exact (refines a.index).symm.trans (all _ mem)
  have a := bit t.first (by simp [Triple.literals])
  have b := bit t.second (by simp [Triple.literals])
  have c := bit t.third (by simp [Triple.literals])
  cases h : t.first.positive <;> cases value <;>
    simp [holds, Literal.eval, ← signs.1, ← signs.2, a, b, c, h, truth, FiniteRegions.indicator]

theorem guard_unsat (kind : Kind) (p : Input) (guarded : zeroGuard kind p = true)
    (w : Fin p.n → Bool) : accepts kind p w = false := by
  have impossible : ¬ p.tape.all (holds kind.exact w) = true := by
    intro accepted
    rcases Bool.or_eq_true_iff.mp guarded with tiny | five
    · obtain ⟨t, seen, bad⟩ := List.any_eq_true.mp tiny
      have h := List.all_eq_true.mp accepted t seen
      rw [repeated_false _ _ _ bad] at h
      contradiction
    · obtain ⟨notExact, complete⟩ := Bool.and_eq_true_iff.mp five
      have notExact : kind.exact = false := by simpa using notExact
      have complete : supports.all (fun xs => p.tape.any (fun t => monoSupport t xs)) = true :=
        (Bool.and_eq_true_iff.mp complete).2
      let bits := PalomarBridge.extend w
      obtain ⟨xs, onFive, value, same⟩ := monochromatic bits
      obtain ⟨t, seen, support⟩ := List.any_eq_true.mp (List.all_eq_true.mp complete xs onFive)
      have h := List.all_eq_true.mp accepted t seen
      rw [notExact, monoSupport_false t w xs support bits (fun i => by simp [bits, PalomarBridge.extend, i.isLt])
        value same] at h
      contradiction
  cases h : p.tape.all (holds kind.exact w)
  · unfold accepts
    rw [h]
    rfl
  · exact (impossible h).elim

def falseCNF : CNF := ⟨0,[[]]⟩

def compile (kind : Kind) (p : Input) : CNF :=
  if zeroGuard kind p then falseCNF else live kind p

theorem false_impossible (w : Fin falseCNF.n → Bool) : ¬falseCNF.Satisfied w := by
  rw [PalomarBridge.satisfied_iff_all]
  change false ≠ true
  decide

def solve (kind : Kind) : ParsimoniousReduction (sourceProblem kind) satProblem where
  map p := compile kind p.val
  witnesses p := by
    change WitnessEquiv {w : Fin p.val.n → Bool // accepts kind p.val w = true}
      (Solutions satProblem (compile kind p.val))
    cases guard : zeroGuard kind p.val
    · rw [show compile kind p.val = live kind p.val by simp [compile, guard]]
      change WitnessEquiv {w : Fin p.val.n → Bool // accepts kind p.val w = true}
        {w : Fin p.val.n → Bool // (live kind p.val).Satisfied w}
      exact (WitnessEquiv.refl _).restrict _ _ (fun w => (live_semantics kind p.val w).symm)
    · rw [show compile kind p.val = falseCNF by simp [compile, guard]]
      have noSource (w : {w : Fin p.val.n → Bool // accepts kind p.val w = true}) : False := by
        have h := w.property
        rw [guard_unsat kind p.val guard w.val] at h
        contradiction
      have noTarget (w : Solutions satProblem falseCNF) : False := false_impossible w.val w.property
      exact ⟨fun w => (noSource w).elim, fun w => (noTarget w).elim,
        fun w => (noSource w).elim, fun w => (noTarget w).elim⟩

theorem local_narrow {n : Nat} (mode : Bool) (t : Triple n) :
    ∀ c ∈ localRows mode t, c.length ≤ 3 := by
  cases mode <;> simp [localRows, Triple.literals]

theorem pin_narrow (n : Nat) (mode : Bool) : ∀ c ∈ pin n mode, c.length ≤ 3 := by
  cases mode <;> simp [pin]

theorem narrow (kind : Kind) (p : Input) : ∀ c ∈ (compile kind p).clauses, c.length ≤ 3 := by
  cases guard : zeroGuard kind p
  · rw [show compile kind p = live kind p by simp [compile, guard]]
    intro c member
    rcases List.mem_append.mp member with h | h
    · obtain ⟨t, _, found⟩ := List.mem_flatMap.mp h
      exact local_narrow _ t c found
    · exact pin_narrow _ _ c h
  · rw [show compile kind p = falseCNF by simp [compile, guard]]
    intro c member
    have eq : c = [] := List.mem_singleton.mp member
    subst c
    exact Nat.zero_le _

def solveThree (kind : Kind) : ParsimoniousReduction (sourceProblem kind) NumericRoutes.threeSatProblem where
  map p := ⟨compile kind p.val,narrow kind p.val⟩
  witnesses p := (solve kind).witnesses p

end NPFormal.TripleBridge
