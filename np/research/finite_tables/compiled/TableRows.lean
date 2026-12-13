import NPFormal.GraphSubset.LocalTupleClauses
import NPFormal.CSP.StarTupleGeneral
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace ClauseTables
open NPFormal FiniteDomainTables FirstTrueStar

/-- The direct table excludes precisely the falsifying signed tuple. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | d+1 => (words d).map (false :: ·) ++ (words d).map (true :: ·)

theorem words_spec (d : Nat) :
    (words d).Nodup ∧ (words d).length=2^d ∧ ∀ x,x∈words d ↔ x.length=d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words,List.nodup_append]
    refine ⟨⟨ih.1.map _ (by simp),ih.1.map _ (by simp),?_⟩,?_,?_⟩
    · intro a h b g eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp g
      simp at eq
    · simp [ih.2.1,Nat.pow_succ,Nat.mul_two]
    · intro x
      cases x with
      | nil => simp
      | cons b x => cases b <;> simp [ih.2.2]

variable {n m : Nat}

def denied (r : List (Literal n)) := r.map fun l => !l.positive

def direct (inc : Fin n → Fin m) (r : List (Literal n)) : Table m :=
  ⟨(r.map Literal.index).map inc,
   (((words r.length).filter (· != denied r)).map (List.map boolCode))⟩

theorem direct_shape (inc : Fin n → Fin m) (r : List (Literal n)) :
    (direct inc r).scope.length=r.length ∧ (direct inc r).tuples.length=2^r.length-1 ∧
    (direct inc r).tuples.Nodup ∧ ∀ y∈(direct inc r).tuples,y.length=r.length := by
  obtain ⟨nd,len,mem⟩ := words_spec r.length
  have inside : denied r∈words r.length := (mem _).mpr (List.length_map _)
  simp only [direct,List.length_map,true_and]
  refine ⟨?_,(nd.filter _).map _ (fun _ _ h e => h (bool_row_injective e)),?_⟩
  · rw [← List.Nodup.erase_eq_filter nd,List.length_erase_of_mem inside,len]
  · intro y h
    obtain ⟨x,seen,rfl⟩ := List.mem_map.mp h
    rw [List.length_map]
    exact (mem x).mp (List.mem_filter.mp seen).1

def hot (r : List (Literal n)) (x : Fin n → Bool) : Prop := ∃ l∈r,l.eval x=true

theorem miss (r : List (Literal n)) (x : Fin n → Bool) :
    (r.map Literal.index).map x≠denied r ↔ hot r x := by
  induction r with
  | nil => simp [denied,hot]
  | cons l r ih =>
    have h : hot (l::r) x ↔ l.eval x=true ∨ hot r x := by
      simp [hot,or_and_right,exists_or]
    rw [h,← ih]
    cases h : l.positive <;> cases b : x l.index <;> simp [denied,Literal.eval,h,b]

theorem direct_iff (inc : Fin n → Fin m) (r : List (Literal n))
    (x : Fin n → Bool) (z : Fin m → Nat) (bits : ∀ i,z (inc i)=boolCode (x i)) :
    (direct inc r).scope.map z∈(direct inc r).tuples ↔ hot r x := by
  let w := (r.map Literal.index).map x
  have word : (direct inc r).scope.map z=w.map boolCode := by
    simp [direct,w,List.map_map,Function.comp_def,bits]
  rw [word,← miss]
  change w.map boolCode ∈ (((words r.length).filter (· != denied r)).map (List.map boolCode)) ↔ w≠_
  have h : w∈words r.length := ((words_spec _).2.2 _).mpr (by simp [w])
  simp only [List.mem_map,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨a,⟨_,ne⟩,same⟩
    exact bool_row_injective same ▸ ne
  exact fun ne => ⟨w,⟨h,ne⟩,rfl⟩

end ClauseTables
