import NPFormal.ExactCover.IndexedExactCover
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.LaminarSupports
open PermutationMatrix

abbrev Support (n : Nat) := Fin n → Bool

def selected {n : Nat} (s : Support n) (w : Fin n → Bool) : Fin n → Bool :=
  fun i => s i && w i

def holds {n : Nat} (columns : List (Support n)) (w : Fin n → Bool) : Prop :=
  ∀ s ∈ columns, ExactlyOne (selected s w)

def indexedColumns (p : IndexedExactCover.Instance) : List (Support p.rows) :=
  (List.finRange p.elements).map (fun e r => p.has r e)

theorem indexed_holds (p : IndexedExactCover.Instance) (w : Fin p.rows → Bool) :
    IndexedExactCover.valid p w ↔ holds (indexedColumns p) w := by
  constructor
  · intro good s member
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    exact (IndexedExactCover.exact_column _).mp (good e)
  · intro good e
    have present : (fun r => p.has r e)∈indexedColumns p :=
      List.mem_map.mpr ⟨e,List.mem_finRange _,rfl⟩
    exact (IndexedExactCover.exact_column _).mpr (good _ present)

theorem same_supports {n : Nat} (old fresh : List (Support n)) (same : ∀ s,s∈old ↔ s∈fresh)
    (w : Fin n → Bool) : holds old w ↔ holds fresh w := by
  exact ⟨fun h s member => h s ((same s).mpr member),
    fun h s member => h s ((same s).mp member)⟩

def below {n : Nat} (left right : Support n) : Prop := ∀ i,left i=true → right i=true

def disjoint {n : Nat} (left right : Support n) : Prop := ∀ i,left i=true → right i=false

def outside {n : Nat} (blocks : List (Support n)) (i : Fin n) : Prop := ∀ b∈blocks,b i=false

def forcedZero {n : Nat} (columns blocks : List (Support n)) (w : Fin n → Bool) : Prop :=
  ∀ i,(∃ c∈columns,c i=true) → outside blocks i → w i=false

theorem selected_iff {n : Nat} (s : Support n) (w : Fin n → Bool) (i : Fin n) :
    selected s w i=true ↔ s i=true ∧ w i=true := by simp [selected]

theorem split_impossible {n : Nat} (a b c : Support n) (w : Fin n → Bool)
    (ac : below a c) (bc : below b c) (apart : disjoint a b)
    (oneA : ExactlyOne (selected a w)) (oneB : ExactlyOne (selected b w))
    (oneC : ExactlyOne (selected c w)) : False := by
  obtain ⟨i,left⟩ := oneA.1
  obtain ⟨j,right⟩ := oneB.1
  have ai := (selected_iff a w i).mp left
  have bj := (selected_iff b w j).mp right
  have same := oneC.2 i j ((selected_iff c w i).mpr ⟨ac i ai.1,ai.2⟩)
    ((selected_iff c w j).mpr ⟨bc j bj.1,bj.2⟩)
  have no := apart i ai.1
  rw [same,bj.1] at no
  contradiction

/-- Outside the distinguished block of a column, every variable in that
    column belongs to none of the distinguished blocks. -/
def projects {n : Nat} (columns blocks : List (Support n)) : Prop :=
  ∀ c∈columns,∃ b∈blocks,below b c ∧
    ∀ i,c i=true → b i=true ∨ outside blocks i

theorem laminar_projects {n : Nat} (columns blocks : List (Support n))
    (included : blocks ⊆ columns)
    (laminar : ∀ a∈columns,∀ b∈columns,below a b ∨ below b a ∨ disjoint a b)
    (apart : ∀ a∈blocks,∀ b∈blocks,a≠b → disjoint a b)
    (inhabited : ∀ a∈blocks,∃ i,a i=true)
    (unique : ∀ c∈columns,∃ b∈blocks,below b c ∧ ∀ a∈blocks,below a c → a=b) :
    projects columns blocks := by
  intro c hc
  obtain ⟨b,hb,bc,alone⟩ := unique c hc
  refine ⟨b,hb,bc,?_⟩
  intro i hit
  by_cases known : b i=true
  · exact Or.inl known
  · refine Or.inr ?_
    intro a ha
    by_cases active : a i=true
    · rcases laminar a (included ha) c hc with ac | ca | apartAC
      · have equal := alone a ha ac
        exact (known (equal ▸ active)).elim
      · by_cases equal : b=a
        · exact (known (equal.symm ▸ active)).elim
        · obtain ⟨j,bj⟩ := inhabited b hb
          have yes := ca j (bc j bj)
          have no := apart b hb a ha equal j bj
          rw [yes] at no
          contradiction
      · have no := apartAC i active
        rw [hit] at no
        contradiction
    · exact Bool.eq_false_iff.mpr active

theorem projected_holds {n : Nat} (columns blocks : List (Support n))
    (included : blocks ⊆ columns) (geometry : projects columns blocks) (w : Fin n → Bool) :
    holds columns w ↔ holds blocks w ∧ forcedZero columns blocks w := by
  constructor
  · intro good
    refine ⟨fun b hb => good b (included hb),?_⟩
    rintro i ⟨c,hc,inside⟩ excluded
    obtain ⟨b,hb,bc,_⟩ := geometry c hc
    obtain ⟨j,hit⟩ := (good b (included hb)).1
    have bj := (selected_iff b w j).mp hit
    apply Bool.eq_false_iff.mpr
    intro wi
    have same := (good c hc).2 j i ((selected_iff c w j).mpr ⟨bc j bj.1,bj.2⟩)
      ((selected_iff c w i).mpr ⟨inside,wi⟩)
    have no := excluded b hb
    rw [← same,bj.1] at no
    contradiction
  · rintro ⟨good,zeros⟩ c hc
    obtain ⟨b,hb,bc,projection⟩ := geometry c hc
    have equal : selected c w=selected b w := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [selected_iff,selected_iff]
      constructor
      · rintro ⟨hit,wi⟩
        rcases projection i hit with hb' | excluded
        · exact ⟨hb',wi⟩
        · have no := zeros i ⟨c,hc,hit⟩ excluded
          rw [wi] at no
          contradiction
      · rintro ⟨hit,wi⟩
        exact ⟨bc i hit,wi⟩
    rw [equal]
    exact good b hb

def witnesses {n : Nat} (columns blocks : List (Support n))
    (included : blocks ⊆ columns) (geometry : projects columns blocks) :
    WitnessEquiv {w : Fin n → Bool // holds columns w}
      {w : Fin n → Bool // holds blocks w ∧ forcedZero columns blocks w} :=
  (WitnessEquiv.refl _).restrict _ _ (projected_holds columns blocks included geometry)

def indexedWitnesses (p : IndexedExactCover.Instance) (blocks : List (Support p.rows))
    (included : blocks ⊆ indexedColumns p) (geometry : projects (indexedColumns p) blocks) :
    WitnessEquiv (Solutions IndexedExactCover.problem p)
      {w : Fin p.rows → Bool // holds blocks w ∧ forcedZero (indexedColumns p) blocks w} :=
  ((WitnessEquiv.refl _).restrict _ _ (indexed_holds p)).trans
    (witnesses (indexedColumns p) blocks included geometry)

end NPFormal.LaminarSupports
