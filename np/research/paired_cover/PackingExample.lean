import CoverPacking
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover.Example
open ClauseFrontier

/-- (¬x ∨ ¬y) ∧ (¬x ∨ ¬z) ∧ (x ∨ y). -/
abbrev source : CNF := ⟨3,[[⟨0,false⟩,⟨2,false⟩],[⟨0,false⟩,⟨1,false⟩],[⟨0,true⟩,⟨1,true⟩]]⟩
def test : Row 3 := [⟨0,false⟩,⟨2,false⟩]
def tape : Tape 3 := source.clauses ++ (List.finRange 3).map pair

theorem emitted : supports source = tape := by
  have fixed (r : Row 3) (mem : r∈source.clauses) : LocalTupleClauses.clause r=r := by
    simp only [source,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;>
      unfold LocalTupleClauses.clause <;>
      rw [LocalTupleClauses.stable_dedup _ (by decide),List.mergeSort_of_pairwise (by decide)]
  have keep : source.clauses.filter (fun r => !LocalTupleClauses.tautological r)=source.clauses := by decide
  have mapped : source.clauses.map LocalTupleClauses.clause=source.clauses :=
    List.map_congr_left fixed |>.trans (List.map_id _)
  have base : LocalTupleClauses.clauses source=source.clauses := by
    unfold LocalTupleClauses.clauses
    rw [keep,mapped,LocalTupleClauses.stable_dedup _ (by decide)]
    apply List.mergeSort_of_pairwise
    decide
  unfold supports raw rows
  rw [base]
  decide

abbrev Word := Fin 6 → Bool
def word (mask : Nat) : Word := fun i => mask.testBit i.val
def bad (i : Fin 6) : Word := word ([7,13,19,22,28,42].get i)
def good : List Word := [word 14,word 21,word 49]

def hits (w : Word) (r : Row 3) : Bool := r.any (read w)
def ok (w : Word) : Bool := decide (chosen w≤3) && tape.all (hits w)

theorem ok_iff (w : Word) : ok w=true ↔ accepts tape w := by
  simp only [ok,hits,accepts,meets,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.any_eq_true]

theorem separated : Packing tape bad := by
  have neg : ∀ i,ok (bad i)=false := by decide
  have table : ∀ i j,i≠j → good.any (fun w => ok w &&
      (List.finRange 6).all (fun a => !(w a) || bad i a || bad j a))=true := by decide
  refine ⟨by decide,fun i h => Bool.noConfusion ((neg i).symm.trans ((ok_iff _).mpr h)),?_⟩
  intro i j ne
  obtain ⟨w,_,seen⟩ := List.any_eq_true.mp (table i j ne)
  obtain ⟨yes,inside⟩ := Bool.and_eq_true_iff.mp seen
  refine ⟨w,(ok_iff _).mp yes,?_⟩
  intro a on
  simpa only [on,Bool.not_true,Bool.false_or,Bool.or_eq_true] using
    (List.all_eq_true.mp inside a (List.mem_finRange a))

theorem optimum (ys : Tape 3) (same : ∀ w,accepts tape w ↔ accepts ys w) :
    tape.length ≤ ys.length ∧ ClauseFrontier.occurrences tape ≤ ClauseFrontier.occurrences ys ∧
    width tape ≤ width ys := by
  have vary : ∀ i : Fin 6, good.any (fun w => ok w && !(w i))=true := by decide
  have notForced (l : Literal 3) : ∃ w, accepts tape w ∧ read w l=false := by
    obtain ⟨w,_,h⟩ := List.any_eq_true.mp (vary (label l))
    exact ⟨w,(ok_iff w).mp (Bool.and_eq_true_iff.mp h).1,
      (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp h).2⟩
  have live : ∃ w, accepts tape w := ⟨word 14,(ok_iff _).mp (by decide)⟩
  have count := packing_bound separated ys same
  have costs := binary_costs ys (by omega) (binary_floor live notForced ys same)
  have size : tape.length=6 ∧ ClauseFrontier.occurrences tape=12 ∧ width tape=2 := by decide
  rw [size.1,size.2.1,size.2.2]
  exact ⟨count,by have := costs.1; omega,costs.2⟩

def six (a b c d e f : Bool) : Word := fun i => [a,b,c,d,e,f].get i

theorem six_id (w : Word) : six (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)=w := by
  funext i
  have all : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide +revert
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def privateMiss (w : Word) : Bool :=
  decide (chosen w ≤ 3) && !(hits w test) && tape.all (fun r => decide (r=test) || hits w r)

theorem unrepaired : test∈tape ∧ ¬∃ w,Failure tape test w := by
  have unique : ∀ a b c d e f : Bool, privateMiss (six a b c d e f)=true →
      (List.finRange 6).all (fun i => six a b c d e f i == word 42 i)=true := by decide
  have impossible : ∀ a b c d e f : Bool, ok (six a b c d e f)=true →
      (six a b c d e f 2 || six a b c d e f 4)=true := by decide
  refine ⟨by decide,?_⟩
  rintro ⟨w,fail⟩
  have miss : privateMiss w=true := by
    simp only [privateMiss,hits,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,
      Bool.or_eq_true,List.any_eq_true,Bool.not_eq_true']
    refine ⟨⟨fail.budget,?_⟩,?_⟩
    · exact Bool.eq_false_iff.mpr (fun h => fail.miss (List.any_eq_true.mp h))
    · intro r hr
      by_cases eq : r=test
      · exact Or.inl eq
      · exact Or.inr (fail.other r hr eq)
  have eq : w=word 42 := by
    have H := unique (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
    rw [six_id] at H
    exact funext fun i => eq_of_beq (List.all_eq_true.mp (H miss) i (List.mem_finRange i))
  obtain ⟨v,hv,sub⟩ := fail.repair ⟨0,false⟩ (by decide)
  rw [eq] at sub
  have H := impossible (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  rw [six_id] at H
  rcases (Bool.or_eq_true _ _).mp (H ((ok_iff v).mpr hv)) with left | right
  · exact (show ¬(read (n:=3) (word 42) ⟨2,false⟩=true ∨
      (⟨2,false⟩ : Literal 3)=⟨0,false⟩) by decide) (sub ⟨2,false⟩ left)
  · exact (show ¬(read (n:=3) (word 42) ⟨1,true⟩=true ∨
      (⟨1,true⟩ : Literal 3)=⟨0,false⟩) by decide) (sub ⟨1,true⟩ right)

end NPFormal.PairedCover.Example
