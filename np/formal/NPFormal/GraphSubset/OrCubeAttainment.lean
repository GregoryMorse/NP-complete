import NPFormal.GraphSubset.OrCubeBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OrCubeBounds
open FiniteRegions

def literal {d : Nat} (i : Fin d) : Cube d := fun j => if i=j then some true else none

def firstTrueCube {d : Nat} (i : Fin d) : Cube d := fun j =>
  if j<i then some false else if j=i then some true else none

def prefixRows (d c : Nat) : List (Cube d) :=
  (List.finRange d).flatMap (fun i => List.replicate c (firstTrueCube i))

theorem prefix_iff {d : Nat} (i : Fin d) (w : Fin d → Bool) :
    holds (firstTrueCube i) w=true ↔ FirstTrueStar.accepts (FirstTrueStar.exact d) w i := by
  rw [holds_iff]
  change (∀ j,firstTrueCube i j=none ∨ firstTrueCube i j=some (w j)) ↔
    ∀ j,FirstTrueStar.allows i j (w j)
  apply forall_congr'
  intro j
  unfold firstTrueCube FirstTrueStar.allows
  by_cases earlier : j<i
  · cases val : w j <;> simp [earlier,val]
  · by_cases same : j=i <;> cases val : w j <;> simp [earlier,same,val]

theorem prefix_fibre {d : Nat} (w : Fin d → Bool) :
    card (List.finRange d) (fun i => holds (firstTrueCube i) w)=if (List.finRange d).any w then 1 else 0 := by
  cases any : (List.finRange d).any w with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    unfold card
    have empty : (List.finRange d).filter (fun i => holds (firstTrueCube i) w)=[] :=
      List.filter_eq_nil_iff.mpr (by
        intro i _ ok
        have hot := ((FirstTrueStar.first_iff w i).mp ((prefix_iff i w).mp ok)).1
        have truth : (List.finRange d).any w=true := List.any_eq_true.mpr ⟨i,List.mem_finRange i,hot⟩
        rw [any] at truth
        contradiction)
    rw [empty] <;> rfl
  | true =>
    have hot : ∃ i,w i=true := by
      obtain ⟨i,_,hit⟩ := List.any_eq_true.mp any
      exact ⟨i,hit⟩
    let witness := (FirstTrueStar.exactWitnesses w hot).encode ()
    let label : Fin d := witness.val
    have scalar : (fun i => holds (firstTrueCube i) w)=(fun i => i==label) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq,prefix_iff]
      exact ⟨fun h => congrArg Subtype.val (FirstTrueStar.exact_unique ⟨i,h⟩ witness),
        fun same => same.symm ▸ witness.property⟩
    rw [scalar]
    unfold card
    rw [List.filter_beq,(List.nodup_finRange d).count_of_mem (List.mem_finRange label)] <;> rfl

theorem card_replicated {A B : Type} (xs : List A) (f : A → B) (p : B → Bool) (c : Nat) :
    card (xs.flatMap (fun a => List.replicate c (f a))) p=c*card xs (fun a => p (f a)) := by
  induction xs with
  | nil => simp [card]
  | cons a rest ih =>
    simp only [card,List.flatMap_cons,List.filter_append,List.length_append,List.filter_replicate] at *
    cases hp : p (f a) <;> simp [hp,ih,Nat.mul_add,Nat.add_comm]

theorem prefix_uniform (d c : Nat) : Uniform (prefixRows d c) c := by
  intro w
  rw [prefixRows,card_replicated,prefix_fibre]
  cases (List.finRange d).any w <;> simp

theorem prefix_length (d c : Nat) : (prefixRows d c).length=c*d := by
  simp [prefixRows,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem mass_replicated {A B : Type} (xs : List A) (f : A → B) (cost : B → Nat) (c : Nat) :
    mass (xs.flatMap (fun a => List.replicate c (f a))) cost=c*mass xs (fun a => cost (f a)) := by
  induction xs with
  | nil => simp [mass]
  | cons a rest ih =>
    simp only [mass,List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate_nat,
      List.map_cons,List.sum_cons] at *
    rw [ih,Nat.mul_add]

theorem prefix_positive {d : Nat} (i : Fin d) : positivePins (firstTrueCube i)=1 := by
  have scalar : (fun j => firstTrueCube i j==some true)=(fun j => j==i) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq]
    by_cases earlier : j<i
    · exact ⟨fun impossible => by simp [firstTrueCube,earlier] at impossible,
        fun same => (Nat.lt_irrefl i.val (same ▸ earlier)).elim⟩
    · simp [firstTrueCube,earlier]
  unfold positivePins
  rw [scalar,card,List.filter_beq,(List.nodup_finRange d).count_of_mem (List.mem_finRange i)] <;> rfl

theorem prefix_negative {d : Nat} (i : Fin d) :
    negativePins (firstTrueCube i)=card (List.finRange d) (fun j => decide (j.val<i.val)) := by
  unfold negativePins
  apply congrArg (card (List.finRange d))
  funext j
  by_cases earlier : j.val<i.val
  · have yes : j<i := earlier
    simp [firstTrueCube,earlier,yes]
  · have no : ¬j<i := earlier
    by_cases same : j=i <;> simp [firstTrueCube,earlier,no,same]

theorem prefix_cost (d c : Nat) : mass (prefixRows d c) pins=c*(d+(PermutationMatrix.pairs d).length) := by
  rw [prefixRows,mass_replicated]
  change c*mass (List.finRange d) (fun i => positivePins (firstTrueCube i)+negativePins (firstTrueCube i))=_
  rw [mass_add]
  have positives := mass_congr (List.finRange d) (fun i => positivePins (firstTrueCube i)) (fun _ => 1) prefix_positive
  have negatives := mass_congr (List.finRange d) (fun i => negativePins (firstTrueCube i)) _ prefix_negative
  rw [positives,negatives,mass_const,Nat.one_mul,List.length_finRange]
  rw [card_swap]
  simp only [PermutationMatrix.pairs,List.length_flatMap,List.length_map,mass,card]

theorem literal_iff {d : Nat} (i : Fin d) (w : Fin d → Bool) : holds (literal i) w=true ↔ w i=true := by
  rw [holds_iff]
  constructor
  · intro h
    have set := h i
    have equal : true=w i := by simpa [literal] using set
    exact equal.symm
  · intro h j
    by_cases same : i=j
    · subst j; simp [literal,h]
    · simp [literal,same]

theorem literal_cost {d : Nat} (i : Fin d) : pins (literal i)=1 := by
  have positive : (fun j => literal i j==some true)=(fun j => j==i) := by
    funext j
    by_cases same : i=j
    · subst j; simp [literal]
    · simp [literal,same,Ne.symm same]
  have negative : (fun j => literal i j==some false)=(fun _ => false) := by
    funext j
    by_cases same : i=j <;> simp [literal,same]
  unfold pins positivePins negativePins card
  rw [positive,negative,List.filter_beq,(List.nodup_finRange d).count_of_mem (List.mem_finRange i)] <;> simp

def decisionRows (d : Nat) : List (Cube d) := (List.finRange d).map literal

theorem decision_support {d : Nat} (w : Fin d → Bool) :
    (∃ r∈decisionRows d,holds r w=true) ↔ (List.finRange d).any w=true := by
  constructor
  · rintro ⟨r,present,yes⟩
    obtain ⟨i,seen,rfl⟩ := List.mem_map.mp present
    exact List.any_eq_true.mpr ⟨i,seen,(literal_iff i w).mp yes⟩
  · intro yes
    obtain ⟨i,seen,accepted⟩ := List.any_eq_true.mp yes
    exact ⟨literal i,List.mem_map.mpr ⟨i,seen,rfl⟩,(literal_iff i w).mpr accepted⟩

theorem decision_size (d : Nat) : (decisionRows d).length=d ∧ mass (decisionRows d) pins=d := by
  refine ⟨by simp [decisionRows],?_⟩
  simp [decisionRows,mass,List.map_map,Function.comp_def,literal_cost,List.map_const']

theorem choose_mono {a b : Nat} (h : a≤b) :
    (PermutationMatrix.pairs a).length≤(PermutationMatrix.pairs b).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [FinitePairCounts.pairs_succ]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

def localEdges {d : Nat} (rows : List (Cube d)) : Nat :=
  (PermutationMatrix.pairs rows.length).length+mass rows pins

theorem decision_size_optimum {d : Nat} (rows : List (Cube d)) (noZero : excludesZero rows)
    (sound : ∀ i,∃ r∈rows,holds r (one i)=true) :
    (decisionRows d).length≤rows.length ∧ localEdges (decisionRows d)≤localEdges rows := by
  obtain ⟨lowV,lowP⟩ := decision_lower rows noZero sound
  obtain ⟨sizeV,sizeP⟩ := decision_size d
  unfold localEdges
  rw [sizeV,sizeP]
  exact ⟨lowV,Nat.add_le_add (choose_mono lowV) lowP⟩

theorem uniform_size_optimum {d c : Nat} (rows : List (Cube d)) (all : Uniform rows c) :
    (prefixRows d c).length≤rows.length ∧ localEdges (prefixRows d c)≤localEdges rows := by
  obtain ⟨lowV,lowP⟩ := uniform_lower rows all
  unfold localEdges
  rw [prefix_length,prefix_cost]
  exact ⟨lowV,Nat.add_le_add (choose_mono lowV) lowP⟩

end NPFormal.OrCubeBounds
