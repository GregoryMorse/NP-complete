import NPFormal.MinimalCores
set_option linter.unusedSimpArgs false
namespace NPFormal.FiniteCores
open MinimalCores

def bad {C W : Type} (holds : C → W → Bool) (worlds : List W) (rows : List C) : Bool :=
  !worlds.any (fun w => accepts holds rows w)

theorem bad_correct {C W : Type} (holds : C → W → Bool) (worlds : List W)
    (complete : ∀ w, w ∈ worlds) (rows : List C) : bad holds worlds rows=true ↔ Unsat holds rows := by
  constructor
  · intro h w
    have no := List.any_eq_false.mp (by simpa [bad] using h) w (complete w)
    simpa using no
  · intro h
    have no : worlds.any (fun w => accepts holds rows w)=false := by
      apply List.any_eq_false.mpr
      intro w _
      simpa using h w
    simp [bad,no]

theorem good_correct {C W : Type} (holds : C → W → Bool) (worlds : List W)
    (complete : ∀ w, w ∈ worlds) (rows : List C) : bad holds worlds rows=false ↔ Sat holds rows := by
  constructor
  · intro h
    have yes : worlds.any (fun w => accepts holds rows w)=true := by simpa [bad] using h
    obtain ⟨w,_,hw⟩ := List.any_eq_true.mp yes
    exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩
    have yes := List.any_eq_true.mpr ⟨w,complete w,hw⟩
    simp [bad,yes]

def check {C W : Type} (holds : C → W → Bool) (worlds : List W) (rows : List C) : Bool :=
  bad holds worlds rows && (deletions rows).all (fun smaller => !bad holds worlds smaller)

theorem check_correct {C W : Type} (holds : C → W → Bool) (worlds : List W)
    (complete : ∀ w, w ∈ worlds) (rows : List C) : check holds worlds rows=true ↔ Minimal holds rows := by
  constructor
  · intro h
    have pair : bad holds worlds rows=true ∧
        (deletions rows).all (fun smaller => !bad holds worlds smaller)=true := by
      simpa only [check,Bool.and_eq_true] using h
    obtain ⟨unsat,deleted⟩ := pair
    apply minimal_of_deletions holds rows ((bad_correct holds worlds complete rows).mp unsat)
    intro smaller hm
    apply (good_correct holds worlds complete smaller).mp
    simpa using List.all_eq_true.mp deleted smaller hm
  · intro minimal
    simp only [check,Bool.and_eq_true]
    refine ⟨(bad_correct holds worlds complete rows).mpr minimal.1,List.all_eq_true.mpr ?_⟩
    intro smaller hm
    have sat := minimal_deletions holds rows minimal smaller hm
    simpa using (good_correct holds worlds complete smaller).mpr sat

/-- An abstract SAT test drives deletion minimization. Its correctness is
    separate; the finite-world adapter below supplies a proved test. -/
def shrink {C : Type} (test : List C → Bool) : Nat → List C → List C
  | 0,rows => rows
  | fuel+1,rows => match (deletions rows).find? test with
      | none => rows
      | some smaller => shrink test fuel smaller

theorem shrink_checked {C : Type} (test : List C → Bool) (fuel : Nat) (rows : List C)
    (room : rows.length≤fuel) (unsat : test rows=true) :
    (shrink test fuel rows).Sublist rows ∧ test (shrink test fuel rows)=true ∧
      ∀ smaller ∈ deletions (shrink test fuel rows), test smaller=false := by
  induction fuel generalizing rows with
  | zero =>
    have empty : rows=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst rows
    exact ⟨List.Sublist.refl _,unsat,by simp [shrink,deletions]⟩
  | succ fuel ih =>
    cases found : (deletions rows).find? test with
    | none =>
      simp only [shrink,found]
      refine ⟨List.Sublist.refl _,unsat,?_⟩
      intro smaller hm
      simpa using List.find?_eq_none.mp found smaller hm
    | some smaller =>
      have hm := List.mem_of_find?_eq_some found
      have ht := List.find?_some found
      obtain ⟨sub,size⟩ := deletion_properties rows smaller hm
      have result := ih smaller (by omega) ht
      simp only [shrink,found]
      exact ⟨result.1.trans sub,result.2⟩

def minimize {C W : Type} (holds : C → W → Bool) (worlds : List W) (rows : List C) : List C :=
  shrink (bad holds worlds) rows.length rows

/-- Actual finite deletion minimization returns an inclusion-minimal core.
    It does not claim a minimum-cardinality core. Empty or duplicate world
    lists are permitted when they enumerate the entire stated world type. -/
theorem minimize_correct {C W : Type} (holds : C → W → Bool) (worlds : List W)
    (complete : ∀ w, w ∈ worlds) (rows : List C) (unsat : Unsat holds rows) :
    (minimize holds worlds rows).Sublist rows ∧ Minimal holds (minimize holds worlds rows) := by
  have h := shrink_checked (bad holds worlds) rows.length rows (by omega)
    ((bad_correct holds worlds complete rows).mpr unsat)
  refine ⟨h.1,minimal_of_deletions holds _ ((bad_correct holds worlds complete _).mp h.2.1) ?_⟩
  intro smaller hm
  exact (good_correct holds worlds complete smaller).mp (h.2.2 smaller hm)

end NPFormal.FiniteCores
