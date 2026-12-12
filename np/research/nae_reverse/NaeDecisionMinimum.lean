import NPFormal.GadgetSubstitution

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeDecisionMinimum
open GadgetSubstitution

abbrev Input := Fin 3 → Bool

def realizes {W : Type} (ports : Fin 3 → W) (reference : W) (formula : Formula W) : Prop :=
  ∀ input : Input, (∃ i, input i = true) ↔
    ∃ word : W → Bool, word reference = false ∧
      (∀ i, word (ports i) = input i) ∧ evaluate .nae formula word = true

private theorem single_evaluation {W : Type} (row : List (Signed W)) (word : W → Bool) :
    evaluate .nae [row] word = rowTruth .nae (row.map (fun x => x.eval word)) := by
  simp [evaluate]

private theorem tape_congr {W : Type} (row : List (Signed W)) (u v : W → Bool)
    (same : ∀ l ∈ row, u l.var = v l.var) :
    evaluate .nae [row] u = evaluate .nae [row] v := by
  rw [single_evaluation,single_evaluation]
  congr 1
  apply List.map_congr_left
  intro a seen
  simp [Signed.eval,same a seen]

private theorem used {W : Type} [DecidableEq W] (ports : Fin 3 → W) (reference : W)
    (off : ∀ i, ports i ≠ reference)
    (row : List (Signed W)) (good : realizes ports reference [row]) (i : Fin 3) :
    ports i ∈ row.map Signed.var := by
  let unit : Input := fun j => decide (i = j)
  obtain ⟨w, anchor, agrees, sat⟩ := (good unit).mp ⟨i, by simp [unit]⟩
  let reset : W → Bool := fun u => if u = ports i then false else w u
  by_cases seen : ports i ∈ row.map Signed.var
  · exact seen
  · have falseAnchor : reset reference = false := by simp [reset,(off i).symm,anchor]
    have allFalse (j : Fin 3) : reset (ports j) = false := by
      by_cases eq : ports j = ports i
      · simp [reset,eq]
      · have neq : i ≠ j := fun h => eq (h.symm ▸ rfl)
        simp [reset,eq,agrees j,unit,neq]
    have kept := tape_congr row w reset (by
      intro l present
      have neq : l.var ≠ ports i := fun same =>
        seen (List.mem_map.mpr ⟨l,present,same⟩)
      simp [reset,neq])
    obtain ⟨_, impossible⟩ := (good (fun _ => false)).mpr ⟨reset,falseAnchor,allFalse,kept.symm ▸ sat⟩
    contradiction

/-- Every preserved input must be visible to a one-row test. Once three
    distinct inputs occupy its three positions, phase complementation
    forces the all-false input to pass whenever the all-true one passes. -/
theorem two_triples_minimum {W : Type} [DecidableEq W] (ports : Fin 3 → W) (reference : W)
    (different : Function.Injective ports) (off : ∀ i, ports i ≠ reference)
    (formula : Formula W) (arity : ∀ row ∈ formula, row.length ≤ 3)
    (good : realizes ports reference formula) : 2 ≤ formula.length := by
  cases formula with
  | nil =>
      obtain ⟨_, impossible⟩ := (good (fun _ => false)).mpr ⟨fun _ => false,rfl,fun _ => rfl,rfl⟩
      contradiction
  | cons row rest =>
      cases rest with
      | cons second rest => simp
      | nil =>
        let inputs := (List.finRange 3).map ports
        have distinct : inputs.Nodup :=
          (List.nodup_finRange _).map ports (fun x y ne eq => ne (different eq))
        have every : ∀ v ∈ row.map Signed.var, v ∈ inputs := by
          intro v found
          by_cases h : v ∈ inputs
          · exact h
          · have nd : (v::inputs).Nodup := List.nodup_cons.mpr ⟨h,distinct⟩
            have bound := nd.length_le_of_subset (l₂ := row.map Signed.var) (by
              intro a ha
              rcases List.mem_cons.mp ha with rfl | inInputs
              · exact found
              · obtain ⟨i,_,rfl⟩ := List.mem_map.mp inInputs
                exact used ports reference off row good i)
            have budget := arity row (by simp)
            have count : inputs.length = 3 := by simp [inputs]
            simp only [List.length_cons,List.length_map,count] at bound
            omega
        obtain ⟨word, anchor, input, accepted⟩ := (good (fun _ => true)).mp ⟨0,rfl⟩
        let flipped : W → Bool := fun i => if i ∈ inputs then !word i else word i
        have refSkipped : reference ∉ inputs := fun seen => by
          obtain ⟨i,_,eq⟩ := List.mem_map.mp seen
          exact off i eq
        have w0 : flipped reference = false := by simp [flipped,refSkipped,anchor]
        have wports (i : Fin 3) : flipped (ports i) = false := by
          have hit : ports i ∈ inputs := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
          simp [flipped,hit,input i]
        have wave : row.map (fun l => l.eval flipped) =
            (row.map (fun l => l.eval word)).map Bool.not := by
          rw [List.map_map]
          apply List.map_congr_left
          intro l seen
          have hit := every l.var (List.mem_map.mpr ⟨l,seen,rfl⟩)
          cases s : l.positive <;> simp [Signed.eval,flipped,hit,s,Function.comp_def]
        have sat : evaluate .nae [row] flipped = true := by
          rw [single_evaluation,wave,nae_negated_values,← single_evaluation]
          exact accepted
        obtain ⟨_, impossible⟩ := (good (fun _ => false)).mpr ⟨flipped,w0,wports,sat⟩
        contradiction

def admits (a b c u : Bool) : Bool :=
  !((a == b) && (b == u)) && !((!u == c) && (c == false))

theorem decision_attains (a b c : Bool) : (a || b || c) = true ↔ ∃ u : Bool, admits a b c u = true := by
  rw [Bool.exists_bool]
  cases a <;> cases b <;> cases c <;> decide

theorem nonuniform_fibers :
    ([false,true].filter (admits true false false)).length = 1 ∧
      ([false,true].filter (admits true false true)).length = 2 := by decide

end NPFormal.NaeDecisionMinimum
