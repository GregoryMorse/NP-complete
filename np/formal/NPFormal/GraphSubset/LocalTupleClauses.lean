import NPFormal.CSP.TableTyping
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.LocalTupleClauses

local instance {n : Nat} : BEq (Literal n) := ⟨fun a b => decide (a=b)⟩
local instance {n : Nat} : LawfulBEq (Literal n) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def signedCode {n : Nat} (l : Literal n) : Int :=
  if l.positive then (l.index.val : Int)+1 else -((l.index.val : Int)+1)

def tautological {n : Nat} (row : List (Literal n)) : Bool :=
  row.any (fun a => row.any (fun b => (a.index==b.index) && (a.positive != b.positive)))

def clause {n : Nat} (row : List (Literal n)) : List (Literal n) :=
  row.eraseDups.mergeSort (fun a b =>
    decide (a.index.val<b.index.val ∨ (a.index=b.index ∧ signedCode a≤signedCode b)))

def clauses (p : CNF) : List (List (Literal p.n)) :=
  (((p.clauses.filter (fun row => !tautological row)).map clause).eraseDups).mergeSort
    (fun a b => decide (a.map signedCode≤b.map signedCode))

def output (p : CNF) : CNF := ⟨p.n,clauses p⟩

theorem clause_member {n : Nat} (row : List (Literal n)) (l : Literal n) :
    l∈clause row ↔ l∈row :=
  (List.mergeSort_perm _ _).mem_iff.trans List.mem_eraseDups

theorem normalized_member (p : CNF) (r : List (Literal p.n)) :
    r∈clauses p ↔ ∃ c∈p.clauses,tautological c=false ∧ clause c=r := by
  unfold clauses
  rw [(List.mergeSort_perm _ _).mem_iff,List.mem_eraseDups,List.mem_map]
  simp only [List.mem_filter,Bool.not_eq_true]
  constructor
  · rintro ⟨c,⟨seen,no⟩,same⟩
    exact ⟨c,seen,by simpa using no,same⟩
  · rintro ⟨c,seen,no,same⟩
    exact ⟨c,⟨seen,by simpa using no⟩,same⟩

theorem tautology_eval {n : Nat} (c : List (Literal n)) (taut : tautological c=true) (w : Fin n → Bool) :
    c.any (fun l => l.eval w)=true := by
  obtain ⟨a,member,other⟩ := List.any_eq_true.mp taut
  obtain ⟨b,second,opposed⟩ := List.any_eq_true.mp other
  have same := eq_of_beq (Bool.and_eq_true _ _ |>.mp opposed).1
  have signs := (Bool.and_eq_true _ _ |>.mp opposed).2
  apply List.any_eq_true.mpr
  cases ha : a.positive <;> cases hb : b.positive <;> simp [ha,hb] at signs
  · by_cases bit : w a.index=true
    · exact ⟨b,second,by simp [Literal.eval,hb,← same,bit]⟩
    · exact ⟨a,member,by simp [Literal.eval,ha,Bool.eq_false_iff.mpr bit]⟩
  · by_cases bit : w a.index=true
    · exact ⟨a,member,by simp [Literal.eval,ha,bit]⟩
    · exact ⟨b,second,by simp [Literal.eval,hb,← same,Bool.eq_false_iff.mpr bit]⟩

theorem clause_eval {n : Nat} (c : List (Literal n)) (w : Fin n → Bool) :
    ((clause c).any fun l => l.eval w)=true ↔ (c.any fun l => l.eval w)=true := by
  simp only [List.any_eq_true,clause_member]

theorem satisfied (p : CNF) (w : Fin p.n → Bool) : (output p).Satisfied w ↔ p.Satisfied w := by
  apply (PalomarBridge.satisfied_iff_all (output p) w).trans
  apply Iff.trans ?_ (PalomarBridge.satisfied_iff_all p w).symm
  change ((clauses p).all fun c => c.any fun l => l.eval w)=true ↔
    (p.clauses.all fun c => c.any fun l => l.eval w)=true
  simp only [List.all_eq_true]
  constructor
  · intro valid row present
    cases t : tautological row with
    | true => exact tautology_eval row t w
    | false => exact (clause_eval row w).mp (valid _ ((normalized_member p _).mpr ⟨row,present,t,rfl⟩))
  · intro valid row present
    have included : row∈clauses p := present
    obtain ⟨old,member,_,rfl⟩ := (normalized_member p row).mp included
    exact (clause_eval old w).mpr (valid old member)

def scopedTables (p : CNF) : ScopedTables.Instance := ⟨p.n,ScopedTables.output (output p)⟩

def scopes (p : CNF) : WitnessEquiv (Solutions satProblem p)
    (Solutions ScopedTables.problem (scopedTables p)) :=
  (WitnessEquiv.refl _).restrict _ _ (fun w =>
    ((ScopedTables.formula_truth (output p) w).trans (satisfied p w)).symm)

-- Scope de-duplication is independent of clause or tuple order.
private theorem dedup {V : Type} [BEq V] [LawfulBEq V] (xs : List V) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a::rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,dedup (rest.filter fun b => !(b==a))⟩
    intro present
    simpa using (List.mem_filter.mp (List.mem_eraseDups.mp present)).2
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem unique_variables (p : CNF) (row : List (Literal p.n)) (present : row∈clauses p) :
    (row.map Literal.index).Nodup := by
  obtain ⟨old,_,notTaut,rfl⟩ := (normalized_member p row).mp present
  have distinct : (clause old).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (dedup _)
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (l:=clause old) ?_ distinct
  intro a b left right ne same
  have polarity : a.positive≠b.positive := by
    intro eq
    apply ne
    cases a
    cases b
    simp_all
  have clash : tautological old=true := List.any_eq_true.mpr ⟨a,(clause_member old a).mp left,
    List.any_eq_true.mpr ⟨b,(clause_member old b).mp right,by simp [same,polarity]⟩⟩
  rw [notTaut] at clash
  contradiction

theorem stable_dedup {V : Type} [BEq V] [LawfulBEq V] (xs : List V) (norm : xs.Nodup) : xs.eraseDups=xs := by
  induction xs with
  | nil => rfl
  | cons v rest ih =>
    have ⟨fresh,distinct⟩ := List.nodup_cons.mp norm
    have filtered : rest.filter (fun a => !(a==v))=rest := List.filter_eq_self.mpr (by
      intro a present
      have ne : a≠v := fun same => fresh (same ▸ present)
      simp [ne])
    rw [List.eraseDups_cons,filtered,ih distinct]

theorem normal (p : CNF) : HiddenTableLayout.Normalized (FiniteDomainTables.boolInstance (scopedTables p)) := by
  intro t present
  obtain ⟨table,inOutput,rfl⟩ := List.mem_map.mp present
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp inOutput
  let signed := row.map ScopedTables.signed
  let scope := ScopedTables.clauseScope signed
  let test := ScopedTables.clauseTest signed
  let rows := (ScopedTables.tabulate scope test).rows
  have unique : scope.Nodup := dedup _
  change scope.Nodup ∧ (rows.map (List.map FiniteDomainTables.boolCode)).Nodup ∧
    ∀ r∈rows.map (List.map FiniteDomainTables.boolCode),r.length=scope.length
  refine ⟨unique,(CSPPrefixNormal.tabulation_unique scope unique test).map _
    (fun _ _ ne eq => ne (FiniteDomainTables.bool_row_injective eq)),?_⟩
  intro r found
  obtain ⟨original,member,rfl⟩ := List.mem_map.mp found
  rw [List.length_map]
  exact CSPPrefixNormal.tabulation_shape scope test original member

end NPFormal.LocalTupleClauses
