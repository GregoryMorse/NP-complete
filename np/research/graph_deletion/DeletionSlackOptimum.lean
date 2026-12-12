import DeletionSlackCNF
import DeletionObstructionOptimum
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionSlackOptimum
open TightCoverBudget GadgetSubstitution
open DeletionSlackCNF (groups hits_iff budget inactive)

theorem vacuous_output {s : Nat} (g : DeletionBudgetAttach.Groups s) (k : Nat)
    (mode : DeletionReachBudget.Mode) (full : s≤k) :
    (budget g k mode).1=FiniteCNF.formula s (DeletionBudgetAttach.rows g) := by
  have absent : DeletionDirectBudget.groups (k+1) (DeletionDirectBudget.slots s)=[] := by
    cases h : DeletionDirectBudget.groups (k+1) (DeletionDirectBudget.slots s) with
    | nil => rfl
    | cons row rest =>
      have member : row∈DeletionDirectBudget.groups (k+1) (DeletionDirectBudget.slots s) := by simp [h]
      have spec := (DeletionDirectBudget.group_spec _ _ _).mp member
      have size := spec.1.length_le
      simp [spec.2,DeletionDirectBudget.slots] at size
      omega
  rw [inactive g k mode full]
  simp [DeletionBudgetAttach.direct,DeletionDirectBudget.output,DeletionDirectBudget.direct,absent,FiniteCNF.formula]

theorem vacuous_lengths {n s : Nat} (edges : Edges n) (core : Fin n → Fin s) (k : Nat)
    (mode : DeletionReachBudget.Mode) (full : s≤k) :
    ((budget (groups edges core) k mode).1.clauses.map List.length)=List.replicate edges.length 2 := by
  rw [vacuous_output _ _ _ full]
  simp [FiniteCNF.formula,DeletionBudgetAttach.rows,groups,List.map_map,Function.comp_def,List.map_const']

theorem ordered_antichain {n s : Nat} (edges : Edges n) (core : Fin n → Fin s)
    (injective : Function.Injective core) (distinct : edges.Nodup)
    (ordered : ∀ e∈edges,e.1.val<e.2.val) : DeletionBlockerOptimum.Antichain (groups edges core) := by
  constructor
  · apply distinct.map
    intro a b different equal
    have same := List.cons.inj equal
    exact different (Prod.ext (injective same.1) (injective (List.cons.inj same.2).1))
  · intro row member
    obtain ⟨e,edge,rfl⟩ := List.mem_map.mp member
    have order := ordered e edge
    have neq : core e.1≠core e.2 := fun eq => (Nat.ne_of_lt order) (congrArg Fin.val (injective eq))
    simp [neq]
  · intro base baseMember candidate candidateMember inside
    obtain ⟨⟨a,b⟩,ab,rfl⟩ := List.mem_map.mp baseMember
    obtain ⟨⟨c,d⟩,cd,rfl⟩ := List.mem_map.mp candidateMember
    have abOrder := ordered (a,b) ab
    have cdOrder := ordered (c,d) cd
    have first : core c∈[core a,core b] := inside (by simp)
    have second : core d∈[core a,core b] := inside (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at first second
    rcases first with ca | cb <;> rcases second with da | db
    · have h₁ := injective ca
      have h₂ := injective da
      subst c d
      simp at cdOrder
    · rw [ca,db]
    · have h₁ := injective cb
      have h₂ := injective da
      subst c d
      exact False.elim (Nat.lt_asymm abOrder cdOrder)
    · have h₁ := injective cb
      have h₂ := injective db
      subst c d
      simp at cdOrder

theorem positive_rows {s : Nat} (g : DeletionBudgetAttach.Groups s) :
    DeletionBudgetAttach.rows g=DeletionObstructionOptimum.clauses g := by
  simp [DeletionBudgetAttach.rows,DeletionObstructionOptimum.clauses,DeletionBlockerOptimum.clauses,
    substitute,substLiteral,Signed.neg,DeletionObstructionOptimum.swap,List.map_map,Function.comp_def]

/-- In the vacuous-budget regime, every competing CNF on the same raw mask
    coordinates must pay for each distinct two-element cover obligation. -/
theorem fixed_mask_minimum {n s : Nat} (edges : Edges n) (core : Fin n → Fin s)
    (injective : Function.Injective core) (distinct : edges.Nodup)
    (ordered : ∀ e∈edges,e.1.val<e.2.val) (target : Formula (Fin s))
    (law : ∀ w,evaluate .cnf target w=true ↔ covers edges (w ∘ core)) :
    let rows := DeletionBudgetAttach.rows (groups edges core)
    rows.length≤target.length ∧ (rows.map List.length).sum≤(target.map List.length).sum ∧
      ClauseCosts.width rows≤ClauseCosts.width target := by
  dsimp only
  rw [positive_rows]
  apply DeletionObstructionOptimum.minimum (ordered_antichain edges core injective distinct ordered)
  intro w
  rw [law,← hits_iff edges core w]
  simp [DeletionBudgetAttach.hits,DeletionObstructionOptimum.hits,List.any_eq_true]

end NPFormal.DeletionSlackOptimum
