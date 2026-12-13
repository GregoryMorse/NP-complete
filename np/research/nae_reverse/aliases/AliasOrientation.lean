import PositiveNaeWitnesses

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeAliases
open TripleBridge PositiveNaeAnchor PositiveNaeRows PositiveNaeDense PositiveNaeWitnesses
open ExactOnePositiveWires (Slots)

/-- Choose the negative orientation precisely for labels with only negative uses.
    Empty labels are retained to preserve their contribution to the count. -/
def invert (p : Input) (i : Fin p.n) : Bool :=
  let seen := fun s => (clean p).tape.any (fun t =>
    t.literals.any (fun l => l.index == i && l.positive == s))
  seen false && !(seen true)

def oriented (p : Input) : Input :=
  let f := fun (l : Literal p.n) => ({l with positive := l.positive != invert p l.index})
  ⟨p.n,(clean p).tape.map (fun t => ⟨f t.first,f t.second,f t.third⟩)⟩

def global (p : Input) : Bool := if h : 0 < p.n then invert p ⟨0,h⟩ else false

/-- A common flip keeps the first coordinate unchanged in both counting modes. -/
def rotate (p : Input) (w : Fin p.n → Bool) : Fin p.n → Bool :=
  fun i => (w i != invert p i) != global p

theorem rotate_twice (p : Input) (w : Fin p.n → Bool) : rotate p (rotate p w) = w := by
  funext i
  unfold rotate
  cases w i <;> cases invert p i <;> cases global p <;> rfl

theorem oriented_accepts (p : Input) (b : Bool) (w : Fin p.n → Bool) :
    accepts (signedKind b) (oriented p) (rotate p w) = accepts (signedKind b) p w := by
  have lit (l : Literal p.n) :
      ({l with positive := l.positive != invert p l.index} : Literal p.n).eval (rotate p w) =
        (l.eval w != global p) := by
    obtain ⟨i,s⟩ := l
    cases s <;> simp only [Literal.eval,rotate] <;>
      cases invert p i <;> cases global p <;> cases w i <;> rfl
  have inv (a c d g : Bool) : truth false (a != g) (c != g) (d != g) = truth false a c d := by
    cases g <;> cases a <;> cases c <;> cases d <;> rfl
  have same : satisfied p.n (rotate p w) (pin p.n b) = satisfied p.n w (pin p.n b) := by
    by_cases h : 0 < p.n
    · have eq : rotate p w ⟨0,h⟩ = w ⟨0,h⟩ := by
        simp [rotate,global,h]
      cases b <;> simp [satisfied,pin,h,Literal.eval,eq]
    · simp [satisfied,pin,h]
  rw [← clean_accepts _ (signed_inexact _) p w]
  simp only [accepts,oriented,signed_inexact,signed_mode,same,List.all_map,
    Function.comp_def,TripleBridge.holds,lit,inv]
  rfl

def orientation (b : Bool) : ParsimoniousReduction (sourceProblem (signedKind b))
    (sourceProblem (signedKind b)) where
  map s := ⟨oriented s.val,by cases b <;> rfl⟩
  witnesses s :=
    let e : WitnessEquiv (Fin s.val.n → Bool) (Fin (oriented s.val).n → Bool) :=
      ⟨rotate s.val,rotate s.val,rotate_twice s.val,rotate_twice s.val⟩
    e.restrict _ _ (fun w => by
      change accepts (signedKind b) s.val w = true ↔
        accepts (signedKind b) (oriented s.val) (rotate s.val w) = true
      rw [oriented_accepts])

end NPFormal.NaeAliases
