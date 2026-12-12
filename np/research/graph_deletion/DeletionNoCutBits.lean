import Init
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionNoCutBits

abbrev Matrix (n : Nat) := Vector Nat n

def cell {n : Nat} (rows : Matrix n) (i j : Fin n) : Bool :=
  (rows.get i).testBit j.val

def row {n : Nat} (i : Fin n) (edges : List (Fin n × Fin n)) : Nat :=
  edges.foldl (fun bits (a,b) => if a = i then bits ||| 2^b.val else bits) 0

private theorem row_fold {n : Nat} (i j : Fin n) (edges : List (Fin n × Fin n)) (bits : Nat) :
    (edges.foldl (fun r (a,b) => if a = i then r ||| 2^b.val else r) bits).testBit j.val = true ↔
      bits.testBit j.val = true ∨ (i,j) ∈ edges := by
  induction edges generalizing bits with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨a,b⟩ := e
    rw [List.foldl_cons,ih,List.mem_cons]
    by_cases start : a = i
    · subst a
      simp [Nat.testBit_or,Nat.testBit_two_pow,Fin.ext_iff,or_assoc]
      constructor <;> rintro (set | same | later)
      all_goals first | exact Or.inl set | exact Or.inr (Or.inl same.symm) | exact Or.inr (Or.inr later)
    · simp [start,Ne.symm start]

def seed {n : Nat} (edges : List (Fin n × Fin n)) : Matrix n :=
  Vector.ofFn (fun i => row i edges)

theorem seed_iff {n : Nat} (edges : List (Fin n × Fin n)) (i j : Fin n) :
    cell (seed edges) i j = true ↔ (i,j) ∈ edges := by
  change (seed edges)[i.val].testBit j.val = true ↔ (i,j) ∈ edges
  simp only [seed,Vector.getElem_ofFn,row,row_fold,Nat.zero_testBit,Bool.false_eq_true,false_or]

/-- Floyd–Warshall updates an entire row with one bitwise union whenever
    its source can reach the pivot. The vector stores only the current rows. -/
def pivot {n : Nat} (rows : Matrix n) (k : Fin n) : Matrix n :=
  Vector.ofFn (fun i => if cell rows i k then rows.get i ||| rows.get k else rows.get i)

theorem pivot_iff {n : Nat} (rows : Matrix n) (i j k : Fin n) :
    cell (pivot rows k) i j = true ↔ cell rows i j = true ∨ (cell rows i k = true ∧ cell rows k j = true) := by
  change (pivot rows k)[i.val].testBit j.val = true ↔ _
  simp only [pivot,Vector.getElem_ofFn,Fin.eta]
  cases cell rows i k
  · simp [cell]
  · simp [Nat.testBit_or,cell]

def close {n : Nat} (rows : Matrix n) : Matrix n := (List.finRange n).foldl pivot rows

end NPFormal.DeletionNoCutBits
