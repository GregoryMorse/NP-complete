import DeletionCliqueBudget
import NPFormal.TypedCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TightCoverCNF
open TightCoverBudget DeletionCliqueBudget

def block {n q : Nat} (owner : Fin n → Fin q) (i : Fin q) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (owner v=i))

def blockClause {n q : Nat} (owner : Fin n → Fin q) (i : Fin q) : List (Literal n) :=
  (block owner i).map (fun v => ⟨v,false⟩)

def edgeClause {n : Nat} (e : Fin n × Fin n) : List (Literal n) :=
  [⟨e.1,true⟩,⟨e.2,true⟩]

/-- The tight reverse codec emits the block clauses first, in partition
    order, followed by the cover-edge clauses in base edge order. -/
def output {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) : CNF :=
  ⟨n,(List.finRange q).map (blockClause owner) ++ edges.map edgeClause⟩

def Filled {n q : Nat} (owner : Fin n → Fin q) (w : Fin n → Bool) : Prop :=
  ∀ i,∃ v,w v=false ∧ owner v=i

/-- If the formula is satisfiable, its requirement to keep a vertex in
    any specified block cannot be dropped while leaving the other rows fixed. -/
theorem block_essential {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q)
    (i : Fin q) (w : Fin n → Bool) (cover : covers edges w) (hits : Filled owner w) :
    ∃ v, covers edges v ∧ (∀ j, j≠i → ∃ a,v a=false ∧ owner a=j) ∧
      ¬∃ a,v a=false ∧ owner a=i := by
  let v := fun a => if owner a=i then true else w a
  have monotone (a : Fin n) (on : w a=true) : v a=true := by simp [v,on]
  refine ⟨v,?_,?_,?_⟩
  · intro (a,b) member
    have either := Bool.or_eq_true_iff.mp (cover (a,b) member)
    exact Bool.or_eq_true_iff.mpr (either.imp (monotone a) (monotone b))
  · intro j different
    obtain ⟨a,kept,group⟩ := hits j
    exact ⟨a,by simp [v,group,different,kept],group⟩
  · rintro ⟨a,kept,group⟩
    simp [v,group] at kept

theorem output_holds {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) (w : Fin n → Bool) :
    (output edges owner).Satisfied w ↔ covers edges w ∧ Filled owner w := by
  have satisfied := PalomarBridge.satisfied_iff_all (output edges owner) w
  have blocks : ((List.finRange q).all (fun i => (blockClause owner i).any (fun l => l.eval w)))=true ↔
      Filled owner w := by
    simp only [blockClause,block,List.all_eq_true,List.mem_finRange,forall_const,List.any_map,
      Function.comp_def,List.any_eq_true,List.mem_filter,decide_eq_true_eq,true_and,Literal.eval,
      Bool.false_eq_true,ite_false]
    constructor
    · intro h i
      obtain ⟨v,matchBlock,kept⟩ := h i
      exact ⟨v,by simpa using kept,matchBlock⟩
    · intro h i
      obtain ⟨v,kept,matchBlock⟩ := h i
      exact ⟨v,matchBlock,by simp [kept]⟩
  have positive : (edges.all (fun e => (edgeClause e).any (fun l => l.eval w)))=true ↔ covers edges w := by
    simp only [List.all_eq_true,edgeClause,List.any_cons,List.any_nil,Bool.or_false,Literal.eval,
      ite_true,covers]
  exact satisfied.trans (by
    change (((List.finRange q).map (blockClause owner) ++ edges.map edgeClause).all
      (fun c => c.any (fun l => l.eval w)))=true ↔ _
    rw [List.all_append,Bool.and_eq_true,List.all_map,List.all_map]
    change (_ ∧ _ ↔ _)
    simp only [Function.comp_def,blocks,positive,and_comm])

theorem filled_upper {n q : Nat} (owner : Fin n → Fin q) (w : Fin n → Bool) (hits : Filled owner w) :
    selectedCount w≤n-q := by
  let kept := (List.finRange n).filter (fun v => !(w v))
  have complete : List.finRange q ⊆ kept.map owner := by
    intro i _
    obtain ⟨v,retained,id⟩ := hits i
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [retained]⟩,id⟩
  have count := (List.nodup_finRange q).length_le_of_subset complete
  simp only [List.length_finRange,List.length_map] at count
  have total := VertexSubsets.complement_card w
  change kept.length+selectedCount w=n at total
  omega

theorem exact_iff {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) (valid : cliques edges owner)
    (fits : q≤n) (w : Fin n → Bool) :
    covers edges w ∧ selectedCount w=n-q ↔ (output edges owner).Satisfied w := by
  rw [output_holds]
  apply and_congr_right
  intro cover
  exact ⟨fun size => tight_cover_fills edges owner valid w cover fits (Nat.le_of_eq size),
    fun hits => Nat.le_antisymm (filled_upper owner w hits) (cover_floor edges owner valid w cover)⟩

def witnesses {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) (valid : cliques edges owner)
    (fits : q≤n) : WitnessEquiv {w // covers edges w ∧ selectedCount w=n-q}
      (Solutions satProblem (output edges owner)) :=
  (WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (exact_iff edges owner valid fits)

def narrowWitnesses {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) (valid : cliques edges owner)
    (fits : q≤n) : WitnessEquiv {w // covers edges w ∧ selectedCount w=n-q}
      (Solutions NumericRoutes.threeSatProblem (TypedCNF.exactPrefix.map (output edges owner))) :=
  (witnesses edges owner valid fits).trans (TypedCNF.exactPrefix.witnesses (output edges owner))

theorem block_lengths {n q : Nat} (owner : Fin n → Fin q) :
    ((List.finRange q).map (fun i => (block owner i).length)).sum=n := by
  let groups := List.finRange q
  let all := groups.flatMap (block owner)
  have unique : all.Nodup := by
    unfold all List.Nodup
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => (List.nodup_finRange n).filter _,?_⟩
    apply (List.nodup_finRange q).imp
    intro i j different a left b right same
    have eqA : owner a=i := of_decide_eq_true (List.mem_filter.mp left).2
    have eqB : owner b=j := of_decide_eq_true (List.mem_filter.mp right).2
    rw [same,eqB] at eqA
    exact different eqA.symm
  have full : List.finRange n ⊆ all := by
    intro v _
    exact List.mem_flatMap.mpr ⟨owner v,List.mem_finRange _,List.mem_filter.mpr ⟨List.mem_finRange _,by simp⟩⟩
  have upper := unique.length_le_of_subset (l₂:=List.finRange n) (fun v _ => List.mem_finRange v)
  have lower := (List.nodup_finRange n).length_le_of_subset full
  have joined := Nat.le_antisymm upper lower
  simpa only [all,groups,List.length_flatMap,Function.comp_def,List.length_finRange] using joined

def splits {n q : Nat} (owner : Fin n → Fin q) : Nat :=
  ((List.finRange q).map (fun i => (block owner i).length-3)).sum

theorem row_lengths {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) :
    (output edges owner).clauses.map List.length=
      (List.finRange q).map (fun i => (block owner i).length) ++ List.replicate edges.length 2 := by
  simp only [output,List.map_append,List.map_map,Function.comp_def,blockClause,List.length_map,edgeClause,
    List.length_cons,List.length_nil,List.map_const']

theorem raw_sizes {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) :
    (output edges owner).n=n ∧ (output edges owner).clauses.length=edges.length+q ∧
      ((output edges owner).clauses.map List.length).sum=2*edges.length+n := by
  refine ⟨rfl,?_,?_⟩
  · simp [output,Nat.add_comm]
  · rw [row_lengths,List.sum_append,block_lengths,List.sum_replicate_nat]
    omega

theorem prefix_inputs {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) :
    let source := PalomarBridge.formula (output edges owner)
    source.length=edges.length+q ∧ FlatCompiler.literals source=2*edges.length+n ∧
      FlatCompiler.auxiliaries source=splits owner := by
  let source := PalomarBridge.formula (output edges owner)
  have lengths : source.map List.length=(output edges owner).clauses.map List.length := by
    simp [source,PalomarBridge.formula,List.map_map,Function.comp_def]
  refine ⟨by simpa [source,PalomarBridge.formula] using (raw_sizes edges owner).2.1,
    by rw [FlatCompiler.literals,lengths]; exact (raw_sizes edges owner).2.2,?_⟩
  have mapped : source.map FlatCompiler.extra = (source.map List.length).map (fun len => len-3) := by
    rw [List.map_map]
    rfl
  change (source.map FlatCompiler.extra).sum=splits owner
  rw [mapped,lengths,row_lengths,List.map_append,List.sum_append,List.map_map]
  simp [Function.comp_def,splits,List.map_replicate]

theorem narrow_sizes {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) :
    let target := (TypedCNF.exactPrefix.map (output edges owner)).val
    target.n=n+splits owner ∧ target.clauses.length=edges.length+q+3*splits owner ∧
      (target.clauses.map List.length).sum=2*edges.length+n+6*splits owner := by
  have input := prefix_inputs edges owner
  have sizes := TypedCNF.exact_shape (output edges owner)
  dsimp only at input sizes ⊢
  rw [input.1,input.2.1,input.2.2] at sizes
  exact sizes

def width (f : CNF) : Nat := (f.clauses.map List.length).foldr max 0

private theorem max_append (a b : List Nat) :
    (a++b).foldr max 0=max (a.foldr max 0) (b.foldr max 0) := by
  induction a with
  | nil => simp
  | cons c cs ih => simp [ih]

private theorem max_pairs (m : Nat) :
    (List.replicate m 2).foldr max 0=if m=0 then 0 else 2 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    by_cases zero : k=0 <;> simp [List.replicate_succ,ih,zero]

theorem raw_width {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) :
    width (output edges owner) =
      max (((List.finRange q).map (fun i => (block owner i).length)).foldr max 0)
        (if edges.length=0 then 0 else 2) := by
  rw [width,row_lengths,max_append,max_pairs]

private theorem clause_width (start : Nat) (row : Complexity.SAT.Clause) :
    ((FlatCompiler.clause start row).map List.length).foldr max 0=min 3 row.length := by
  match row with
  | [] | [_] | [_,_] | [_,_,_] => simp [FlatCompiler.clause]
  | a::b::c::d::rest =>
    rw [FlatCompiler.clause]
    simp [clause_width (start+1) (FlatCompiler.positive start::c::d::rest),Nat.min_eq_left]
termination_by row.length

private theorem formula_width (start : Nat) (rows : Complexity.SAT.CNF) :
    ((FlatCompiler.formula start rows).map List.length).foldr max 0=min 3 ((rows.map List.length).foldr max 0) := by
  induction rows generalizing start with
  | nil => rfl
  | cons row rest ih =>
    simp only [FlatCompiler.formula,List.map_append,max_append,clause_width,ih,List.map_cons,List.foldr_cons,
      Nat.min_max_distrib_left]

theorem narrow_width (f : CNF) : width (TypedCNF.exactPrefix.map f).val=min 3 (width f) := by
  have bounded := (FlatCompiler.output_parameters f).2.2.2.2
  have shape := (TypedCNF.shape (FlatCompiler.output f) bounded).2.2
  unfold width
  change ((TypedCNF.input (FlatCompiler.output f) bounded).clauses.map List.length).foldr max 0=_
  rw [shape]
  change ((FlatCompiler.formula f.n (PalomarBridge.formula f)).map List.length).foldr max 0=_
  rw [formula_width]
  simp only [PalomarBridge.formula,List.map_map,Function.comp_def,List.length_map]

end NPFormal.TightCoverCNF
