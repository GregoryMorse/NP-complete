import PortGraphLayout
import PortSplice
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortGraph
open GuardedClauses PermutationMatrix PortSplice

structure Choice {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool)
    (bits : Fin r → Bool) where
  pick : Fin m → Position r width
  belongs : ∀ c,t.owner (pick c).1 (pick c).2=c
  chosenSign : ∀ c,bits (pick c).1=t.positive (pick c).1 (pick c).2
  full : mandatory=true → ∀ j i,bits j=t.positive j i → pick (t.owner j i)=⟨j,i⟩

section Build
variable {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (bits : Fin r → Bool)

def chooseIndex (mandatory : Bool) (c : Fin m) (sat : ∃ q,(clauseLayout t mandatory).lit bits c q=true) :
    {q : Fin (owned t c).length // (clauseLayout t mandatory).lit bits c q=true} :=
  select (vertices _) _ sat

def optionalChoice (sat : ∀ c,∃ q,(clauseLayout t false).lit bits c q=true) :
    Choice t false bits where
  pick c := (owned t c).get (chooseIndex t bits false c (sat c)).val
  belongs c := (mem_owned ..).mp (List.get_mem ..)
  chosenSign c := eq_of_beq (chooseIndex t bits false c (sat c)).property
  full h := by cases h

def exactChoice (sat : ∀ c,ExactlyOne ((clauseLayout t true).lit bits c)) :
    Choice t true bits where
  pick c := (owned t c).get (chooseIndex t bits true c (sat c).1).val
  belongs c := (mem_owned ..).mp (List.get_mem ..)
  chosenSign c := eq_of_beq (chooseIndex t bits true c (sat c).1).property
  full _ j i matchSign := by
    let c := t.owner j i
    obtain ⟨index,bound,found⟩ := List.mem_iff_getElem.mp ((mem_owned t c ⟨j,i⟩).mpr rfl)
    let q : Fin (owned t c).length := ⟨index,bound⟩
    have atQ : (owned t c).get q=⟨j,i⟩ := found
    have good : (clauseLayout t true).lit bits c q=true := by
      change (bits ((owned t c).get q).1 == t.positive ((owned t c).get q).1 ((owned t c).get q).2)=true
      rw [atQ]
      exact beq_iff_eq.mpr matchSign
    have same := (sat c).2 _ _ (chooseIndex t bits true c (sat c).1).property good
    exact congrArg (owned t c).get same |>.trans atQ

end Build

section Via
variable {r m : Nat} {width : Fin r → Nat} {t : Tape width m} {mandatory : Bool} {bits : Fin r → Bool}
variable (choice : Choice t mandatory bits)

def Choice.search (v : Vertex width m) : Option (Fin m) :=
  (List.finRange m).find? (fun c => decide (fromPosition t (choice.pick c)=v))

def Choice.via (v : Vertex width m) : Option (Vertex width m) :=
  (choice.search v).map Vertex.clause

theorem Choice.selected (c : Fin m) : choice.search (fromPosition t (choice.pick c))=some c := by
  unfold Choice.search
  let scan : Fin m → Bool := fun k => decide (fromPosition t (choice.pick k)=fromPosition t (choice.pick c))
  change (List.finRange m).find? scan=some c
  cases result : (List.finRange m).find? scan with
  | some k =>
    have seen := List.find?_some (p:=scan) result
    have found : fromPosition t (choice.pick k)=fromPosition t (choice.pick c) := of_decide_eq_true seen
    have same := fromPosition_injective t found
    have own := congrArg (fun p : Position r width => t.owner p.1 p.2) same
    simp only [choice.belongs] at own
    rw [own]
  | none => exact (List.find?_eq_none.mp result c (List.mem_finRange _) (by simp [scan])).elim

theorem Choice.via_selected (c : Fin m) :
    choice.via (fromPosition t (choice.pick c))=some (.clause c) := by
  simp [Choice.via,choice.selected]

theorem Choice.via_shape {v w : Vertex width m} (h : choice.via v=some w) :
    ∃ c,fromPosition t (choice.pick c)=v ∧ w=.clause c := by
  obtain ⟨c,out,same⟩ := Option.map_eq_some_iff.mp h
  unfold Choice.search at out
  have seen := List.find?_some out
  exact ⟨c,of_decide_eq_true seen,same.symm⟩

theorem Choice.via_spine (k : Fin (r+1)) : choice.via (.spine k)=none := by
  cases h : choice.via (.spine k) with
  | none => rfl
  | some w =>
    obtain ⟨c,same,_⟩ := choice.via_shape h
    cases same

theorem Choice.via_end (j : Fin r) (a : Fin (rowSize (width j))) (boundary : IsEnd a) :
    choice.via (.row j a)=none := by
  cases h : choice.via (.row j a) with
  | none => rfl
  | some w =>
    obtain ⟨c,same,_⟩ := choice.via_shape h
    rcases pickEq : choice.pick c with ⟨k,i⟩
    rw [pickEq] at same
    have sameRow : k=j := (Vertex.row.inj same).1
    subst k
    have shape : entry (t.positive j) i=a := eq_of_heq (Vertex.row.inj same).2
    exact (not_end_of_port_range i _ (entry_bounds (t.positive j) i).1
      (entry_bounds (t.positive j) i).2 (shape.symm ▸ boundary)).elim

end Via

def orderedStep (dir : Bool) (a b : Nat) : Prop :=
  if dir then a+1=b else b+1=a

theorem aStep_follow {d : Nat} (positive : Fin d → Bool) (i : Fin d) (dir : Bool)
    (same : dir=positive i) (b : Fin (rowSize d))
    (step : orderedStep dir (entry positive i).val b.val) : b=leave positive i := by
  subst dir
  apply Fin.ext
  cases p : positive i <;>
    simp only [orderedStep,entry,leave,p,Bool.false_eq_true,ite_false,ite_true,portA,portB] at * <;> omega

theorem aStep_matches {d : Nat} (positive : Fin d → Bool) (i : Fin d) (dir : Bool)
    (step : orderedStep dir (entry positive i).val (leave positive i).val) : dir=positive i := by
  cases p : positive i <;> cases dir <;>
    simp only [orderedStep,entry,leave,p,Bool.false_eq_true,ite_false,ite_true,portA,portB] at * <;> omega

theorem Choice.row_step {r m : Nat} {width : Fin r → Nat} {t : Tape width m} {mandatory : Bool}
    {bits : Fin r → Bool} (choice : Choice t mandatory bits) (j : Fin r)
    (a b : Fin (rowSize (width j))) (step : orderedStep (bits j) a.val b.val) :
    link (Arc t mandatory) choice.via (.row j a) (.row j b) := by
  unfold link
  split
  · rename_i absent
    refine ⟨rfl,?_,?_⟩
    · cases h : bits j
      · exact Or.inr (by simpa only [orderedStep,h,Bool.false_eq_true,ite_false] using step)
      · exact Or.inl (by simpa only [orderedStep,h,ite_true] using step)
    · rintro strict ⟨i,sourceLabel,targetLabel⟩
      have matchSign := aStep_matches (t.positive j) i (bits j) (by rwa [sourceLabel,targetLabel])
      have pick := choice.full strict j i matchSign
      have hits := choice.via_selected (t.owner j i)
      rw [pick] at hits
      have label : fromPosition t ⟨j,i⟩=.row j a := congrArg (Vertex.row j) (Fin.ext sourceLabel)
      rw [label,absent] at hits
      cases hits
  · rename_i w hit
    obtain ⟨c,sourceLabel,rfl⟩ := choice.via_shape hit
    have picked := choice.belongs c
    have fits := choice.chosenSign c
    rcases pickEq : choice.pick c with ⟨k,i⟩
    rw [pickEq] at sourceLabel picked fits
    have sameRow : k=j := (Vertex.row.inj sourceLabel).1
    subst k
    have aEq : a=entry (t.positive j) i := (eq_of_heq (Vertex.row.inj sourceLabel).2).symm
    have bEq := aStep_follow (t.positive j) i _ fits b (by simpa only [aEq] using step)
    exact ⟨⟨i,aEq,picked⟩,⟨i,bEq,picked⟩⟩

end NPFormal.PortGraph
