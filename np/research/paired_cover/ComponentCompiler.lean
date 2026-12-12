import LocalCertificates
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover.Small
open ClauseFrontier Blocks MaxSatBridge
variable {n : Nat} {p q : CNF}

/-- The satisfiability bit comes from the same bounded lookup as the
component optimum. It lets us collapse any product with an empty factor. -/
structure Compiled (p : CNF) where
  tests : Tape p.n
  valid : Certified p tests
  live : Bool
  existence : live=true ↔ ∃ a,p.Satisfied a

def finish (t : Tape p.n) (cert : Certified p t) : Compiled p where
  tests := t
  valid := cert
  live := (table p.clauses).any id
  existence := by
    simp only [table,List.any_map,Function.comp_def,id_eq,List.any_eq_true]
    constructor
    · rintro ⟨a,_,ok⟩
      exact ⟨a,(all_hits p a).mpr (List.all_eq_true.mp ok)⟩
    · rintro ⟨a,h⟩
      exact ⟨a,enumerated a,List.all_eq_true.mpr ((all_hits _ _).mp h)⟩

theorem formula_live :
    (∃ w,(formula p q).Satisfied w) ↔ (∃ x,p.Satisfied x) ∧ (∃ y,q.Satisfied y) := by
  constructor
  · rintro ⟨w,ok⟩
    let x := fun i : Fin p.n => w (i.castAdd q.n)
    let y := fun j : Fin q.n => w (j.natAdd p.n)
    have restore : w=Fin.addCases x y := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [x,y,Fin.addCases_left,Fin.addCases_right]
    rw [restore] at ok
    obtain ⟨a,b⟩ := (formula_spec p q x y).mp ok
    exact ⟨⟨_,a⟩,⟨_,b⟩⟩
  · rintro ⟨⟨a,h⟩,⟨b,k⟩⟩
    exact ⟨_,(formula_spec p q a b).mpr ⟨h,k⟩⟩

def append (a : Compiled p) (b : Compiled q) : Compiled (formula p q) where
  tests := if a.live && b.live then combine a.tests b.tests else [[]]
  live := a.live && b.live
  existence := by rw [Bool.and_eq_true_iff,a.existence,b.existence,formula_live]
  valid := by
    by_cases yes : (a.live && b.live)=true
    · erw [ite_eq_left yes]
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨x,hx⟩ := a.existence.mp l
      obtain ⟨y,hy⟩ := b.existence.mp r
      exact subsystems a.valid b.valid hx hy
    · erw [ite_eq_right yes]
      apply rejected
      intro w hw
      obtain ⟨l,r⟩ := formula_live.mp ⟨w,hw⟩
      exact yes (Bool.and_eq_true_iff.mpr ⟨a.existence.mpr l,b.existence.mpr r⟩)

theorem append_price (a : Compiled p) (b : Compiled q) :
    let t := (append a b).tests
    (t.length,ClauseFrontier.occurrences t,width t) =
      if a.live && b.live then
        (a.tests.length+b.tests.length,
         ClauseFrontier.occurrences a.tests+ClauseFrontier.occurrences b.tests,
         max (width a.tests) (width b.tests))
      else (1,0,0) := by
  obtain ⟨num,inc,wid,_⟩ := price a.tests b.tests
  simp only [append]
  by_cases yes : (a.live && b.live)=true
  · erw [ite_eq_left yes,ite_eq_left yes]
    exact Prod.ext num (Prod.ext inc wid)
  · erw [ite_eq_right yes,ite_eq_right yes]
    rfl

def witnessed (h : Compiled p) :
    WitnessEquiv (Solutions satProblem p) (Solutions coverProblem (instanceOf h.tests)) :=
  (direct.witnesses p).trans ((WitnessEquiv.refl _).restrict _ _ (fun w =>
    (interpreted (supports p) w).trans ((h.valid.same w).trans (interpreted h.tests w).symm)))

def dual (h : Compiled p) :
    WitnessEquiv (Solutions satProblem p) (Solutions hittingProblem (transpose (instanceOf h.tests))) :=
  (witnessed h).trans (coverToHitting.witnesses _)

def strict (h : Compiled p) := append h (finish _ (p:=FreePair.free)
  ⟨fun _ => Iff.rfl,clean_support _,FreePair.unit_optimal⟩)

def counted (h : Compiled p) :
    WitnessEquiv (Solutions coverProblem (instanceOf (strict h).tests))
      (Solutions satProblem p × Fin 2) := by
  apply (witnessed (strict h)).symm.trans
  change WitnessEquiv (Solutions satProblem (formula p FreePair.free)) _
  rw [←FreePair.emitted p]
  exact tag.witnesses p

def countedDual (h : Compiled p) :
    WitnessEquiv (Solutions hittingProblem (transpose (instanceOf (strict h).tests)))
      (Solutions satProblem p × Fin 2) :=
  (coverToHitting.witnesses _).symm.trans (counted h)

theorem physical (h : Compiled p) (t : Tape p.n) (clean : ∀ r∈t,r.Nodup)
    (same : ∀ w,Covers (instanceOf t) w ↔ Covers (instanceOf h.tests) w) :
    (instanceOf h.tests).elements ≤ (instanceOf t).elements ∧
    (transpose (instanceOf h.tests)).rows ≤ (transpose (instanceOf t)).rows ∧
    incidences (instanceOf h.tests) ≤ incidences (instanceOf t) ∧
    incidences (transpose (instanceOf h.tests)) ≤ incidences (transpose (instanceOf t)) ∧
    width h.tests ≤ width t := by
  obtain ⟨num,inc,wid⟩ := h.valid.optimum t (fun w =>
    (interpreted _ _).symm.trans ((same w).trans (interpreted _ _)))
  have cmp : incidences (instanceOf h.tests) ≤ incidences (instanceOf t) := by
    rw [physical_cost _ h.valid.simple,physical_cost _ clean]
    exact inc
  exact ⟨num,num,cmp,by
    unfold incidences
    rw [SetCoverILP.transpose_incidences,SetCoverILP.transpose_incidences]
    exact cmp,wid⟩

end NPFormal.PairedCover.Small
