import NPFormal.GraphSubset.LocalTupleClauses
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PartitionNormalize
open LocalTupleClauses

local instance {n : Nat} : BEq (Literal n) := ⟨fun a b => decide (a=b)⟩
local instance {n : Nat} : LawfulBEq (Literal n) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

/-- CP01 sorts signed integers within each clause before sorting the clause list. -/
def signedClause {n : Nat} (row : List (Literal n)) : List (Literal n) :=
  (clause row).mergeSort (fun a b => decide (signedCode a≤signedCode b))

def rows (p : CNF) : List (List (Literal p.n)) :=
  (((p.clauses.filter (fun row => !tautological row)).map signedClause).eraseDups).mergeSort
    (fun a b => decide (a.map signedCode≤b.map signedCode))

def output (p : CNF) : CNF := ⟨p.n,rows p⟩

theorem literal_member {n : Nat} (row : List (Literal n)) (l : Literal n) :
    l ∈ signedClause row ↔ l ∈ row :=
  (List.mem_mergeSort).trans (clause_member row l)

theorem row_member (p : CNF) (r : List (Literal p.n)) :
    r ∈ rows p ↔ ∃ c ∈ p.clauses,tautological c=false ∧ signedClause c=r := by
  simp only [rows,List.mem_mergeSort,List.mem_eraseDups,List.mem_map,List.mem_filter]
  exact ⟨fun ⟨c,⟨seen,no⟩,same⟩ => ⟨c,seen,by simpa using no,same⟩,
    fun ⟨c,seen,no,same⟩ => ⟨c,⟨seen,by simpa using no⟩,same⟩⟩

theorem signed_eval {n : Nat} (r : List (Literal n)) (w : Fin n → Bool) :
    ((signedClause r).any fun l => l.eval w)=true ↔ (r.any fun l => l.eval w)=true := by
  simp only [List.any_eq_true,literal_member]

theorem preserves (p : CNF) (w : Fin p.n → Bool) : p.Satisfied w ↔ (output p).Satisfied w := by
  apply (PalomarBridge.satisfied_iff_all p w).trans
  apply Iff.trans ?_ (PalomarBridge.satisfied_iff_all (output p) w).symm
  change (p.clauses.all fun c => c.any fun l => l.eval w)=true ↔
    ((rows p).all fun c => c.any fun l => l.eval w)=true
  simp only [List.all_eq_true]
  constructor
  · intro valid row present
    obtain ⟨original,member,_,rfl⟩ := (row_member p row).mp present
    exact (signed_eval original w).mpr (valid original member)
  · intro valid row present
    cases taut : tautological row with
    | true => exact tautology_eval row taut w
    | false => exact (signed_eval row w).mp (valid _ ((row_member p _).mpr ⟨row,present,taut,rfl⟩))

def normalize : ParsimoniousReduction satProblem satProblem :=
  ⟨output,fun p => (WitnessEquiv.refl _).restrict _ _ (preserves p)⟩

end NPFormal.PartitionNormalize
