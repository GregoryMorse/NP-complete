import NPFormal.CSP.OneHotTables
import NPFormal.CSP.StarTupleBounds
import NPFormal.OrdinaryCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OneHotBounds
open GadgetSubstitution PermutationMatrix

def Compiles {n : Nat} (f : Formula (Fin n)) : Prop :=
  ∀ w,evaluate .cnf f w=true ↔ ExactlyOne w

private abbrev clause {n : Nat} (w : Fin n → Bool) (row : List (Signed (Fin n))) : Bool :=
  row.any (fun l => l.eval w)

private def pairWord {n : Nat} (i j : Fin n) (v : Fin n) : Bool :=
  OneHotTables.label i v || OneHotTables.label j v

private theorem rejected_row {n : Nat} (f : Formula (Fin n)) (ok : Compiles f)
    (w : Fin n → Bool) (bad : ¬ExactlyOne w) : ∃ row∈f,clause w row=false := by
  have failed : evaluate .cnf f w=false := Bool.eq_false_iff.mpr (fun h => bad ((ok w).mp h))
  obtain ⟨row,member,rejects⟩ := List.all_eq_false.mp failed
  exact ⟨row,member,Bool.eq_false_iff.mpr (by
    simpa [rowTruth,List.any_map,Function.comp_def] using rejects)⟩

private theorem accepts_singleton {n : Nat} {f : Formula (Fin n)} (ok : Compiles f)
    {row : List (Signed (Fin n))} (member : row∈f) (i : Fin n) :
    clause (OneHotTables.label i) row=true := by
  have accepted := (ok _).mpr (OneHotTables.label_one i)
  simpa [evaluate,rowTruth,List.any_map] using List.all_eq_true.mp accepted row member

private theorem changed_literal {n : Nat} {row : List (Signed (Fin n))} {a b : Fin n → Bool}
    (i : Fin n) (only : ∀ v,v≠i → a v=b v)
    (no : clause a row=false) (yes : clause b row=true) :
    ∃ l∈row,l.var=i ∧ l.eval a=false ∧ l.eval b=true := by
  obtain ⟨l,member,good⟩ := List.any_eq_true.mp yes
  have bad : l.eval a=false := Bool.eq_false_iff.mpr (List.any_eq_false.mp no l member)
  refine ⟨l,member,?_,bad,good⟩
  by_cases same : l.var=i
  · exact same
  · have unchanged : l.eval a=l.eval b := by simp [Signed.eval,only l.var same]
    simp [bad,good] at unchanged

private theorem zero_width {n : Nat} {f : Formula (Fin n)} (ok : Compiles f)
    {row : List (Signed (Fin n))} (member : row∈f)
    (falseAtZero : clause (fun _ => false) row=false) : n≤row.length := by
  have each (i : Fin n) : i∈row.map Signed.var := by
    have only : ∀ v,v≠i → (false : Bool)=OneHotTables.label i v := by
      intro v different
      simp [OneHotTables.label,different]
    obtain ⟨l,seen,atI,_,_⟩ := changed_literal i only falseAtZero (accepts_singleton ok member i)
    exact List.mem_map.mpr ⟨l,seen,atI⟩
  have bound := (List.nodup_finRange n).length_le_of_subset
    (l₂ := row.map Signed.var) (fun i _ => each i)
  simpa using bound

private theorem zero_positive {n : Nat} {row : List (Signed (Fin n))}
    (no : clause (fun _ => false) row=false) : (row.any fun l => !l.positive)=false := by
  simpa [Signed.eval] using no

private theorem pair_not_one {n : Nat} (p : FirstTrueStar.StrictPair n) :
    ¬ExactlyOne (pairWord p.val.1 p.val.2) := by
  intro one
  have eq := one.2 p.val.1 p.val.2 (by simp [pairWord,OneHotTables.label])
    (by simp [pairWord,OneHotTables.label])
  exact (Nat.ne_of_lt p.property) (congrArg Fin.val eq)

private theorem pair_negative {n : Nat} {f : Formula (Fin n)} (ok : Compiles f)
    {row : List (Signed (Fin n))} (member : row∈f) (i j : Fin n)
    (bad : clause (pairWord i j) row=false) : (⟨j,false⟩ : Signed (Fin n))∈row := by
  have only : ∀ v,v≠j → pairWord i j v=OneHotTables.label i v := by
    intro v different
    simp [pairWord,OneHotTables.label,different]
  obtain ⟨l,seen,atJ,no,_⟩ := changed_literal j only bad (accepts_singleton ok member i)
  cases l with
  | mk v positive =>
    change v=j at atJ
    subst v
    cases positive
    · exact seen
    · simp [pairWord,OneHotTables.label,Signed.eval] at no

private theorem pair_excludes {n : Nat} {row : List (Signed (Fin n))} {i j v : Fin n}
    (bad : clause (pairWord i j) row=false) (lit : (⟨v,false⟩ : Signed (Fin n))∈row) :
    v=i ∨ v=j := by
  have no := List.any_eq_false.mp bad _ lit
  by_cases atI : v=i
  · exact Or.inl atI
  · exact Or.inr (by simpa [Signed.eval,pairWord,OneHotTables.label,atI] using no)

private theorem distinct_pairs {n : Nat} {f : Formula (Fin n)} (ok : Compiles f)
    {row : List (Signed (Fin n))} (member : row∈f) (p q : FirstTrueStar.StrictPair n)
    (pBad : clause (pairWord p.val.1 p.val.2) row=false)
    (qBad : clause (pairWord q.val.1 q.val.2) row=false) : p=q := by
  have swapped : pairWord p.val.2 p.val.1=pairWord p.val.1 p.val.2 := by
    funext v
    exact Bool.or_comm _ _
  have left := pair_excludes qBad (pair_negative ok member p.val.2 p.val.1 (swapped.symm ▸ pBad))
  have right := pair_excludes qBad (pair_negative ok member p.val.1 p.val.2 pBad)
  have hp := p.property
  have hq := q.property
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  all_goals
    rcases left with h | h <;> rcases right with g | g
    all_goals have h' := congrArg Fin.val h; have g' := congrArg Fin.val g; omega

private def negative {n : Nat} (row : List (Signed (Fin n))) : Bool :=
  row.any fun l => !l.positive

private theorem negative_width {n : Nat} {f : Formula (Fin n)} (ok : Compiles f)
    {row : List (Signed (Fin n))} (member : row∈f) (neg : negative row=true) :
    2≤row.length := by
  cases row with
  | nil => simp [negative] at neg
  | cons l tail =>
    cases tail with
    | nil =>
      have sign : l.positive=false := by simpa [negative] using neg
      have yes := accepts_singleton ok member l.var
      simp [clause,Signed.eval,sign,OneHotTables.label] at yes
    | cons head tail => simp

private theorem filtered_pair_count {n : Nat} (f : Formula (Fin n)) (ok : Compiles f) :
    n*(n-1)/2≤(f.filter negative).length := by
  classical
  let ps := FirstTrueStar.strictPairs n
  have existsRow (p : FirstTrueStar.StrictPair n) :=
    rejected_row f ok (pairWord p.val.1 p.val.2) (pair_not_one p)
  let pick := fun p => Classical.choose (existsRow p)
  have witness (p : FirstTrueStar.StrictPair n) :
      pick p∈f ∧ clause (pairWord p.val.1 p.val.2) (pick p)=false :=
    Classical.choose_spec (existsRow p)
  have unique : (ps.values.map pick).Nodup :=
    ps.nodup.map _ (fun p q different same =>
      different (distinct_pairs ok (witness p).1 p q (witness p).2
        (by rw [same]; exact (witness q).2)))
  have enough := unique.length_le_of_subset (l₂:=f.filter negative) (by
    intro row member
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp member
    refine List.mem_filter.mpr ⟨(witness p).1,List.any_eq_true.mpr ?_⟩
    exact ⟨⟨p.val.2,false⟩,pair_negative ok (witness p).1 p.val.1 p.val.2 (witness p).2,rfl⟩)
  simpa only [List.length_map,ps,FirstTrueStar.strictPairs_length] using enough

private theorem partition_cost {A : Type} (p : A → Bool) (w : A → Nat) (xs : List A) :
    (xs.map w).sum=((xs.filter p).map w).sum+((xs.filter fun a => !p a).map w).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h,ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem sum_at_least {A : Type} (w : A → Nat) (xs : List A) (k : Nat)
    (bounds : ∀ a∈xs,k≤w a) : k*xs.length≤(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := bounds a (List.mem_cons_self)
    have tail := ih (fun b h => bounds b (List.mem_cons_of_mem a h))
    simp only [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    omega

private theorem item_le_sum (xs : List Nat) (item : Nat) (seen : item∈xs) : item≤xs.sum := by
  induction xs with
  | nil => simp at seen
  | cons head xs ih =>
    rcases List.mem_cons.mp seen with same | tail
    · simp [same]
    · have included := ih tail
      simp only [List.sum_cons]
      omega

/-- All clauses may use arbitrary signs, repeated literals and arbitrary widths.
    Only the declared one-hot coordinates are available. -/
theorem lower_bounds {n : Nat} (f : Formula (Fin n)) (ok : Compiles f) :
    1+n*(n-1)/2≤f.length ∧ n+2*(n*(n-1)/2)≤(f.map List.length).sum := by
  obtain ⟨row,member,zero⟩ := rejected_row f ok (fun _ => false) (by simp [ExactlyOne])
  have single := zero_width ok member zero
  have pos : row∈(f.filter fun c => !negative c) :=
    List.mem_filter.mpr ⟨member,by simp [negative,zero_positive zero]⟩
  have somePositive := List.length_pos_of_mem pos
  have pairCount := filtered_pair_count f ok
  have posCost : row.length≤(((f.filter fun c => !negative c).map List.length).sum) :=
    item_le_sum _ _ (List.mem_map.mpr ⟨row,pos,rfl⟩)
  have negCost := sum_at_least List.length (f.filter negative) 2
    (fun clause seen => negative_width ok (List.mem_filter.mp seen).1 (List.mem_filter.mp seen).2)
  have lengthPartition := partition_cost negative (fun _ => 1) f
  simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at lengthPartition
  have costPartition := partition_cost negative List.length f
  omega

theorem pairwise_optimal {n : Nat} (competitor : Formula (Fin n)) (ok : Compiles competitor) :
    let concrete := oneRows n id
    concrete.length≤competitor.length ∧
      (concrete.map List.length).sum≤(competitor.map List.length).sum := by
  have bounds := lower_bounds competitor ok
  have count := FinitePairCounts.pairs_double n
  simp only [oneRows,List.length_cons,List.length_map,List.length_finRange,List.map_cons,
    List.map_map,Function.comp_def,List.length_cons,List.length_nil,List.sum_cons,List.map_const',
    List.sum_replicate_nat] at *
  rw [FinitePairCounts.pairs_length]
  omega

def witnesses {n : Nat} (f : Formula (Fin n)) (ok : Compiles f) :
    WitnessEquiv (Fin n) (Solutions satProblem (FiniteCNF.formula n f)) :=
  (OneHotTables.oneHot n).trans
    (((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => (ok w).symm)).trans
      (FiniteCNF.formulaWitnesses n f))

theorem count_eq {n : Nat} (f : Formula (Fin n)) (ok : Compiles f) :
    EncodingBounds.modelCount n (PalomarBridge.formula (FiniteCNF.formula n f))=n := by
  change EncodingBounds.modelCount (FiniteCNF.formula n f).n
    (PalomarBridge.formula (FiniteCNF.formula n f))=n
  simpa [vertices] using OrdinaryCNF.count_of_equiv _ (witnesses f ok) (vertices n)

theorem factor_one {n : Nat} (f : Formula (Fin n)) (ok : Compiles f)
    (nonempty : 0<n) (q : Nat) (positive : 0<q)
    (scaled : EncodingBounds.modelCount n (PalomarBridge.formula (FiniteCNF.formula n f))=n*q) :
    q=1 := by
  rw [count_eq f ok] at scaled
  have atMost : q≤1 := Nat.le_of_not_gt (fun beyond => by
    have more := Nat.mul_lt_mul_of_pos_left beyond nonempty
    rw [Nat.mul_one,← scaled] at more
    exact (Nat.lt_irrefl _) more)
  omega

end NPFormal.OneHotBounds
