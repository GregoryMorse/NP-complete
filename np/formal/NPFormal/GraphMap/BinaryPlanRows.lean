import NPFormal.GraphMap.BinaryGraphWords
import NPFormal.CSP.TableScript
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BinaryPlanRows
open GadgetSubstitution GraphMapTables GraphMapRelations
open GraphMapData (Instance)

structure Cost where
  helpers : Nat
  rows : Nat
  occurrences : Nat
  deriving DecidableEq

def noLarger (a b : Cost) : Prop :=
  a.helpers≤b.helpers ∧ a.rows≤b.rows ∧ a.occurrences≤b.occurrences

instance (a b : Cost) : Decidable (noLarger a b) :=
  inferInstanceAs (Decidable (a.helpers≤b.helpers ∧ a.rows≤b.rows ∧ a.occurrences≤b.occurrences))

def forbiddenCost (widthThree : Bool) (d f : Nat) : Cost :=
  let s := if widthThree then d-3 else 0
  ⟨f*s,f*(1+3*s),f*(d+6*s)⟩

def supportCost (widthThree : Bool) (d q : Nat) : Cost :=
  let s := if widthThree then d-2 else 0
  let t := if widthThree then q-3 else 0
  ⟨q*(1+s)+t,q*(d+1+3*s)+1+3*t,q*(3*d+1+6*s)+q+6*t⟩

def useSupport (widthThree prefer : Bool) (d f q : Nat) : Bool :=
  let forbidden := forbiddenCost widthThree d f
  let supports := supportCost widthThree d q
  if noLarger forbidden supports then false
  else if noLarger supports forbidden then true else prefer

theorem selected_not_strictly_dominated (widthThree prefer : Bool) (d f q : Nat) :
    let a := forbiddenCost widthThree d f
    let b := supportCost widthThree d q
    let use := useSupport widthThree prefer d f q
    (use=true → ¬noLarger a b) ∧ (use=false → noLarger b a → noLarger a b) := by
  unfold useSupport
  dsimp only
  split <;> rename_i first
  · exact ⟨fun equal => Bool.false_ne_true equal |>.elim,fun _ _ => first⟩
  · split <;> rename_i last
    · exact ⟨fun _ => first,fun equal => (Bool.false_ne_true equal.symm).elim⟩
    · exact ⟨fun _ => first,fun _ bad => (last bad).elim⟩

inductive Job (V : Type) where
  | clause : List (Signed V) → Job V
  | matchRows : Formula V → Job V

def truth {V : Type} (w : V → Bool) : Job V → Bool
  | .clause row => row.any (fun l => l.eval w)
  | .matchRows choices => choices.any (fun row => !(row.any (fun l => l.eval w)))

def map {V W : Type} (rename : Signed V → Signed W) : Job V → Job W
  | .clause row => .clause (row.map rename)
  | .matchRows choices => .matchRows (choices.map (List.map rename))

theorem map_truth {V W : Type} (rename : Signed V → Signed W) (a : V → Bool) (b : W → Bool)
    (agree : ∀ l,(rename l).eval b=l.eval a) (job : Job V) :
    truth b (map rename job)=truth a job := by
  cases job <;> simp [map,truth,List.any_map,List.map_map,Function.comp_def,agree]

def cell (widthThree prefer : Bool) (mode : Mode) (p : Instance) (e : PairAt p) :
    List (Job (BinaryGraphWords.Port p)) :=
  let good := (GraphMapOneHot.pairs p).filter (fun ab => test mode p e ab.1 ab.2)
  let bad := GraphMapOneHot.rejected mode p e
  if bad.isEmpty then []
  else if useSupport widthThree prefer (2*BinaryGraphWords.bits p.targets) bad.length good.length then
    [.matchRows (good.map (BinaryGraphWords.mismatch e))]
  else bad.map (fun ab => .clause (BinaryGraphWords.mismatch e ab))

theorem cell_valid (widthThree prefer : Bool) (mode : Mode) (p : Instance) (e : PairAt p)
    (w : Fin p.sources → Fin p.targets) :
    (cell widthThree prefer mode p e).all (truth (BinaryGraphWords.word (p:=p) w))=true ↔
      requirements mode p e (w e.1) (w e.2) := by
  unfold cell
  dsimp only
  split
  · next empty =>
      have gone := List.isEmpty_iff.mp empty
      have allowed : requirements mode p e (w e.1) (w e.2) := by
        apply Classical.byContradiction
        intro banned
        have present := (GraphMapOneHot.mem_rejected mode p e (w e.1,w e.2)).mpr banned
        rw [gone] at present
        exact List.not_mem_nil present
      simp [allowed]
  · split
    · simp only [List.all_cons,List.all_nil,Bool.and_true,truth,List.any_map,List.any_eq_true,
        Function.comp_def,Bool.not_eq_true',BinaryGraphWords.mismatch_false,List.mem_filter,
        GraphMapOneHot.mem_pairs,true_and,GraphMapTables.test_iff]
      constructor
      · rintro ⟨ab,ok,rfl⟩
        exact ok
      · intro ok
        exact ⟨(w e.1,w e.2),ok,rfl⟩
    · simp only [List.all_map,List.all_eq_true,Function.comp_def,GraphMapOneHot.mem_rejected,truth]
      constructor
      · intro guards
        apply Classical.byContradiction
        intro ban
        have rejected := (BinaryGraphWords.mismatch_false p e (w e.1,w e.2) w).mpr rfl
        exact Bool.false_ne_true (rejected.symm.trans (guards _ ban))
      · intro ok ab ban
        cases fail : (BinaryGraphWords.mismatch e ab).any (fun l => l.eval (BinaryGraphWords.word w))
        · have same := (BinaryGraphWords.mismatch_false p e ab w).mp fail
          rw [same] at ban
          exact (ban ok).elim
        · rfl

def jobs (widthThree prefer : Bool) (mode : Mode) (p : Instance) : List (Job (BinaryGraphWords.Port p)) :=
  (BinaryGraphWords.domainRows p).map Job.clause ++
    (GraphMapTables.selected mode p).flatMap (cell widthThree prefer mode p)

theorem domains_test (p : Instance) (positive : 0<p.targets) (a : BinaryGraphWords.Port p → Bool) :
    ((BinaryGraphWords.domainRows p).map Job.clause).all (truth a)=true ↔ BinaryGraphWords.Domains a := by
  rw [← BinaryGraphWords.domain_valid p positive]
  simp [truth,evaluate,rowTruth,List.all_map,List.any_map,Function.comp_def]

theorem source_word (widthThree prefer : Bool) (mode : Mode) (p : Instance)
    (positive : 0<p.targets) (w : Fin p.sources → Fin p.targets) :
    (jobs widthThree prefer mode p).all (truth (BinaryGraphWords.word (p:=p) w))=true ↔
      (GraphMapData.problem mode).valid p w := by
  have domain := (domains_test p positive _).mpr ((BinaryGraphWords.witnesses p).encode w).property
  change ((BinaryGraphWords.domainRows p).map Job.clause).all (truth (BinaryGraphWords.word w))=true at domain
  rw [jobs,List.all_append,Bool.and_eq_true,domain,List.all_flatMap,List.all_eq_true]
  simp only [true_and,cell_valid,valid_iff]

def witnesses (widthThree prefer : Bool) (mode : Mode) (p : Instance) (positive : 0<p.targets) :
    WitnessEquiv (Solutions (GraphMapData.problem mode) p)
      {a : BinaryGraphWords.Port p → Bool // (jobs widthThree prefer mode p).all (truth a)=true} := by
  let e := BinaryGraphWords.witnesses p
  let cs := jobs widthThree prefer mode p
  have validDomain (a : {a : BinaryGraphWords.Port p → Bool // cs.all (truth a)=true}) :
      BinaryGraphWords.Domains a.val := by
    have accepted := a.property
    change ((BinaryGraphWords.domainRows p).map Job.clause ++
      (GraphMapTables.selected mode p).flatMap (cell widthThree prefer mode p)).all (truth a.val)=true at accepted
    rw [List.all_append,Bool.and_eq_true] at accepted
    exact (domains_test p positive _).mp accepted.1
  exact {
    encode := fun w => ⟨(e.encode w.val).val,(source_word widthThree prefer mode p positive w.val).mpr w.property⟩
    decode := fun a => by
      let lift : {w : BinaryGraphWords.Port p → Bool // BinaryGraphWords.Domains w} :=
        ⟨a.val,validDomain a⟩
      let w := e.decode lift
      have same : BinaryGraphWords.word (p:=p) w=a.val := congrArg Subtype.val (e.encode_decode lift)
      exact ⟨w,(source_word widthThree prefer mode p positive w).mp (by rw [same];exact a.property)⟩
    decode_encode := fun w => Subtype.ext (e.decode_encode w.val)
    encode_decode := fun a => by
      apply Subtype.ext
      let admitted := (⟨a.val,validDomain a⟩ : {a : BinaryGraphWords.Port p → Bool // BinaryGraphWords.Domains a})
      change (e.encode (e.decode admitted)).val=admitted.val
      exact congrArg Subtype.val (e.encode_decode admitted) }

end NPFormal.BinaryPlanRows
