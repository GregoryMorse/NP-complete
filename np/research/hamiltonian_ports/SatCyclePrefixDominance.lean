import SatCycleSuffixSizes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatCyclePrefixDominance
open SatCycleSuffixes SatCycleSuffixSizes SatPortSizes

def prefixed (f : CNF) : CNF := (TypedCNF.exactPrefix.map f).val

def helpers (f : CNF) : Nat := FlatCompiler.auxiliaries (PalomarBridge.formula f)

private theorem empty_clause (start : Nat) (row : Complexity.SAT.Clause) :
    [] ∈ FlatCompiler.clause start row ↔ row=[] := by
  have aux : ∀ k,∀ row : Complexity.SAT.Clause,row.length=k → ∀ start,
      [] ∈ FlatCompiler.clause start row ↔ row=[] := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k lower =>
      intro row size fresh
      match row with
      | [] => simp [FlatCompiler.clause]
      | [a] => simp [FlatCompiler.clause]
      | [a,b] => simp [FlatCompiler.clause]
      | [a,b,c] => simp [FlatCompiler.clause]
      | a::b::c::d::rest =>
        have smaller : (FlatCompiler.positive fresh::c::d::rest).length<k := by
          simp only [List.length_cons] at size ⊢
          omega
        have tail := lower _ smaller _ rfl (fresh+1)
        simp [FlatCompiler.clause,tail]
  exact aux row.length row rfl start

private theorem empty_flat (start : Nat) (rows : Complexity.SAT.CNF) :
    [] ∈ FlatCompiler.formula start rows ↔ [] ∈ rows := by
  induction rows generalizing start with
  | nil => rfl
  | cons row rest tail =>
    simp only [FlatCompiler.formula,List.mem_append,empty_clause,tail,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private theorem empty_bridge (f : CNF) : [] ∈ PalomarBridge.formula f ↔ [] ∈ f.clauses := by
  simp only [PalomarBridge.formula,List.mem_map]
  constructor
  · rintro ⟨row,present,empty⟩
    exact (List.map_eq_nil_iff.mp empty) ▸ present
  · intro empty
    exact ⟨[],empty,rfl⟩

private theorem bad_iff (f : CNF) : ExactOneEmission.bad f=true ↔ [] ∈ f.clauses := by
  change f.clauses.any List.isEmpty=true ↔ _
  simp only [List.any_eq_true,List.isEmpty_iff]
  constructor
  · rintro ⟨_,present,rfl⟩
    exact present
  · intro present
    exact ⟨[],present,rfl⟩

theorem bad_preserved (f : CNF) : ExactOneEmission.bad (prefixed f)=ExactOneEmission.bad f := by
  have data : PalomarBridge.formula (prefixed f)=FlatCompiler.formula f.n (PalomarBridge.formula f) :=
    TypedCNF.formula_round_trip _ _ _
  apply Bool.eq_iff_iff.mpr
  rw [bad_iff,bad_iff,← empty_bridge (prefixed f),data,empty_flat,empty_bridge]

theorem prefix_sizes (f : CNF) :
    (prefixed f).n=f.n+helpers f ∧ (prefixed f).clauses.length=f.clauses.length+3*helpers f ∧
      literals (prefixed f)=literals f+6*helpers f := by
  simpa only [prefixed,helpers,literals,PalomarBridge.formula,FlatCompiler.literals,List.length_map,
    List.map_map,Function.comp_def] using TypedCNF.exact_shape f

theorem directed_excess (f : CNF) (good : ExactOneEmission.bad f=false) (nonempty : f.clauses≠[]) :
    exactOrder (prefixed f)=exactOrder f+159*helpers f ∧
      exactArcs (prefixed f)=exactArcs f+330*helpers f := by
  have pos : 0<f.n := by
    by_cases zero : f.n=0
    · exact (nonempty (SatPorts.good_zero_clauses f good zero)).elim
    · omega
  have shape := prefix_sizes f
  have prefixGood : ExactOneEmission.bad (prefixed f)=false := (bad_preserved f).trans good
  have prefixPos : (prefixed f).n≠0 := by have := shape.1; omega
  have prefixNonempty : (prefixed f).clauses≠[] := by
    have length := List.length_pos_iff.mpr nonempty
    have rows := shape.2.1
    exact List.length_pos_iff.mp (by omega)
  have one : pins f=1 := ite_eq_right (by simpa only [List.isEmpty_iff] using nonempty)
  have prefixOne : pins (prefixed f)=1 := ite_eq_right (by simpa only [List.isEmpty_iff] using prefixNonempty)
  have gates := gates_length f good
  have prefixGates := gates_length (prefixed f) prefixGood
  simp only [exactOrder,exactArcs,good,prefixGood,Bool.false_eq_true,ite_false,
    ite_eq_right (Nat.ne_of_gt pos),ite_eq_right prefixPos,one,prefixOne]
  rcases shape with ⟨vars,rows,slots⟩
  constructor <;> omega

theorem undirected_excess (f : CNF) (good : ExactOneEmission.bad f=false) (nonempty : f.clauses≠[]) :
    let direct := ((SatPorts.exact false).map f).val
    let chain := (chainedOutput (prefixed f)).val
    chain.n=direct.n+477*helpers f ∧
      (FiniteGraphCounts.edges chain.adjacent).length=
        (FiniteGraphCounts.edges direct.adjacent).length+648*helpers f := by
  have live : 0<f.n := by
    by_cases zero : f.n=0
    · exact (nonempty (SatPorts.good_zero_clauses f good zero)).elim
    · omega
  have shape := (prefix_sizes f).1
  have prefixLive : 0<(prefixed f).n := by omega
  have prefixGood : ExactOneEmission.bad (prefixed f)=false := (bad_preserved f).trans good
  have direct := exact_undirected_sizes f
  have chain := exact_undirected_sizes (prefixed f)
  rw [direct_live_or_false (prefixed f) (.inl prefixLive)] at chain
  simp only [good,prefixGood,Bool.false_eq_true,ite_false,ite_eq_right (Nat.ne_of_gt live),
    ite_eq_right (Nat.ne_of_gt prefixLive)] at direct chain
  have dn := congrArg Prod.fst direct
  have de := congrArg Prod.snd direct
  have cn := congrArg Prod.fst chain
  have ce := congrArg Prod.snd chain
  have deltas := directed_excess f good nonempty
  dsimp only at dn de cn ce ⊢
  rcases deltas with ⟨order,arcs⟩
  constructor <;> omega

theorem empty_prefix (f : CNF) (empty : f.clauses=[]) : prefixed f=f := by
  have zero : helpers f=0 := by simp [helpers,PalomarBridge.formula,empty,FlatCompiler.auxiliaries]
  have vars : (prefixed f).n=f.n := by simpa only [zero,Nat.add_zero] using (prefix_sizes f).1
  have rows : (prefixed f).clauses=[] := List.length_eq_zero_iff.mp
    (by simpa only [empty,zero,Nat.mul_zero,Nat.add_zero,List.length_nil] using (prefix_sizes f).2.1)
  rcases f with ⟨n,cs⟩
  change cs=[] at empty
  subst cs
  rcases shape : prefixed (⟨n,[]⟩ : CNF) with ⟨m,ds⟩
  rw [shape] at vars rows
  have dim : m=n := vars
  subst m
  have blank : ds=[] := rows
  subst ds
  rfl

theorem direct_dominates_width_prefix (f : CNF) :
    let direct := ((SatPorts.exact false).map f).val
    let chain := (chainedOutput (prefixed f)).val
    direct.n≤chain.n ∧
      (FiniteGraphCounts.edges direct.adjacent).length≤(FiniteGraphCounts.edges chain.adjacent).length := by
  dsimp only
  by_cases good : ExactOneEmission.bad f=false
  · by_cases empty : f.clauses=[]
    · rw [empty_prefix f empty]
      exact direct_dominates_split f
    · obtain ⟨size,edges⟩ := undirected_excess f good empty
      exact ⟨by omega,by omega⟩
  · have bad := Bool.eq_true_of_ne_false good
    have prefixBad : ExactOneEmission.bad (prefixed f)=true := (bad_preserved f).trans bad
    rw [← direct_live_or_false (prefixed f) (.inr prefixBad)]
    have impossible f' (h : ExactOneEmission.bad f'≠false) :
        (SatPorts.exact false).map f'=SatPorts.impossible false := dite_eq_right h
    rw [impossible f good,impossible (prefixed f) (by rw [prefixBad]; decide)]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩

end NPFormal.SatCyclePrefixDominance
