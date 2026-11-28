import Std
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

/- Complete clause recognition for nonnegative, distinct-coordinate thresholds.
   Shared weighted-threshold and single-clause semantics. -/
namespace NPFormal.WeightedClause

def mass {A : Type} (xs : List A) (f : A → Nat) : Nat := (xs.map f).sum
def indicator (b : Bool) : Nat := if b then 1 else 0
def value {A : Type} (xs : List A) (w : A → Nat) (bits : A → Bool) : Nat :=
  mass xs (fun i => w i * indicator (bits i))
def lightMass {A : Type} (xs : List A) (w : A → Nat) (d : Nat) : Nat :=
  mass xs (fun i => if w i < d then w i else 0)
def holds {A : Type} (xs : List A) (support bits : A → Bool) : Prop :=
  ∃ i ∈ xs, support i = true ∧ bits i = true
def heavy {A : Type} (w : A → Nat) (d : Nat) : A → Bool :=
  fun i => decide (d ≤ w i)

theorem mass_congr {A : Type} (xs : List A) (f g : A → Nat)
    (same : ∀ i ∈ xs, f i = g i) : mass xs f = mass xs g :=
  congrArg List.sum (List.map_congr_left same)

theorem mass_mono {A : Type} (xs : List A) (f g : A → Nat)
    (below : ∀ i ∈ xs, f i ≤ g i) : mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    have head := below i (by simp)
    have tail := ih (fun j member => below j (by simp [member]))
    change f i + mass xs f ≤ g i + mass xs g
    omega

theorem member_le_mass {A : Type} (xs : List A) (f : A → Nat) (i : A)
    (member : i ∈ xs) : f i ≤ mass xs f := by
  induction xs with
  | nil => simp at member
  | cons j xs ih =>
    rcases List.mem_cons.mp member with first | later
    · change f i ≤ f j + mass xs f
      rw [first]
      omega
    · have rest := ih later
      change f i ≤ f j + mass xs f
      omega

theorem true_heavy_reaches {A : Type} (xs : List A) (w : A → Nat) (d : Nat) (bits : A → Bool)
    (accepted : holds xs (heavy w d) bits) : d ≤ value xs w bits := by
  obtain ⟨i,member,large,selected⟩ := accepted
  have bound : d ≤ w i := of_decide_eq_true large
  have summand := member_le_mass xs (fun j => w j * indicator (bits j)) i member
  simp only [selected,indicator,ite_true,Nat.mul_one] at summand
  exact Nat.le_trans bound summand

theorem no_heavy_below_light {A : Type} (xs : List A) (w : A → Nat) (d : Nat) (bits : A → Bool)
    (absent : ¬holds xs (heavy w d) bits) : value xs w bits ≤ lightMass xs w d := by
  apply mass_mono
  intro i member
  by_cases light : w i < d
  · rw [ite_eq_left light]
    cases bits i <;> simp [indicator]
  · have large : d ≤ w i := by omega
    have unselected : bits i = false := by
      cases selected : bits i
      · rfl
      · exact False.elim (absent ⟨i,member,by simpa [heavy] using large,selected⟩)
    simp [light,unselected,indicator]

theorem light_le_total {A : Type} (xs : List A) (w : A → Nat) (d : Nat) :
    lightMass xs w d ≤ mass xs w := by
  apply mass_mono
  intro i _
  split <;> omega

theorem heavy_equivalence {A : Type} (xs : List A) (w : A → Nat) (d : Nat)
    (small : lightMass xs w d < d) (bits : A → Bool) :
    d ≤ value xs w bits ↔ holds xs (heavy w d) bits := by
  constructor
  · intro accepted
    by_cases witnessed : holds xs (heavy w d) bits
    · exact witnessed
    · have bound := no_heavy_below_light xs w d bits witnessed
      omega
  · exact true_heavy_reaches xs w d bits

def singleton {A : Type} [DecidableEq A] (i : A) : A → Bool := fun j => decide (j = i)

theorem mass_zero {A : Type} (xs : List A) (f : A → Nat) (zero : ∀ i ∈ xs, f i = 0) :
    mass xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have head := zero i (by simp)
    have tail := ih (fun j member => zero j (by simp [member]))
    change f i + mass xs f = 0
    rw [head,tail]

theorem singleton_value {A : Type} [DecidableEq A] (xs : List A) (unique : xs.Nodup)
    (w : A → Nat) (i : A) (member : i ∈ xs) : value xs w (singleton i) = w i := by
  induction xs with
  | nil => simp at member
  | cons j xs ih =>
    have fresh := (List.nodup_cons.mp unique).1
    have rest := (List.nodup_cons.mp unique).2
    by_cases same : j = i
    · subst i
      have tail : value xs w (singleton j) = 0 := mass_zero xs _ (by
        intro k later
        have distinct : k ≠ j := fun eq => fresh (eq ▸ later)
        simp [singleton,indicator,distinct])
      change w j * indicator (singleton j j) + value xs w (singleton j) = w j
      simp [singleton,indicator,tail]
    · have later : i ∈ xs := by
        rcases List.mem_cons.mp member with first | later
        · exact False.elim (same first.symm)
        · exact later
      change w j * indicator (singleton i j) + value xs w (singleton i) = w i
      rw [ih rest later]
      simp [singleton,indicator,same]

theorem singleton_holds {A : Type} [DecidableEq A] (xs : List A) (support : A → Bool)
    (i : A) (member : i ∈ xs) : holds xs support (singleton i) ↔ support i = true := by
  constructor
  · rintro ⟨j,_,present,selected⟩
    have same : j = i := of_decide_eq_true selected
    simpa [same] using present
  · intro present
    exact ⟨i,member,present,by simp [singleton]⟩

theorem support_forced {A : Type} [DecidableEq A] (xs : List A) (unique : xs.Nodup)
    (w : A → Nat) (d : Nat) (support : A → Bool)
    (equivalent : ∀ bits, d ≤ value xs w bits ↔ holds xs support bits)
    (i : A) (member : i ∈ xs) : support i = heavy w d i := by
  have eqv := equivalent (singleton i)
  rw [singleton_value xs unique w i member,singleton_holds xs support i member] at eqv
  cases selected : support i
  · have absent : ¬d ≤ w i := fun accepted => Bool.false_ne_true (selected ▸ eqv.mp accepted)
    simp [heavy,absent]
  · have accepted : d ≤ w i := eqv.mpr selected
    simp [heavy,accepted]

theorem light_assignment {A : Type} (xs : List A) (w : A → Nat) (d : Nat) :
    value xs w (fun i => decide (w i < d)) = lightMass xs w d := by
  apply mass_congr
  intro i _
  by_cases light : w i < d <;> simp [indicator,light]

theorem necessary_light_bound {A : Type} [DecidableEq A] (xs : List A) (unique : xs.Nodup)
    (w : A → Nat) (d : Nat) (support : A → Bool)
    (equivalent : ∀ bits, d ≤ value xs w bits ↔ holds xs support bits) :
    lightMass xs w d < d := by
  have absent : ¬holds xs support (fun i => decide (w i < d)) := by
    rintro ⟨i,member,present,light⟩
    have support_eq := support_forced xs unique w d support equivalent i member
    have heavy_true : heavy w d i = true := support_eq.symm.trans present
    have large : d ≤ w i := of_decide_eq_true heavy_true
    have small : w i < d := of_decide_eq_true light
    omega
  have rejected : ¬d ≤ value xs w (fun i => decide (w i < d)) :=
    fun accepted => absent ((equivalent _).mp accepted)
  rw [light_assignment] at rejected
  omega

theorem complete_criterion {A : Type} [DecidableEq A] (xs : List A) (unique : xs.Nodup)
    (w : A → Nat) (d : Nat) :
    (∃ support, ∀ bits, d ≤ value xs w bits ↔ holds xs support bits) ↔ lightMass xs w d < d := by
  constructor
  · rintro ⟨support,equivalent⟩
    exact necessary_light_bound xs unique w d support equivalent
  · intro small
    exact ⟨heavy w d,heavy_equivalence xs w d small⟩

theorem support_occurrences {A : Type} [DecidableEq A] (xs : List A) (unique : xs.Nodup)
    (w : A → Nat) (d : Nat) (support : A → Bool)
    (equivalent : ∀ bits, d ≤ value xs w bits ↔ holds xs support bits) :
    mass xs (fun i => indicator (support i)) = mass xs (fun i => indicator (heavy w d i)) := by
  apply mass_congr
  intro i member
  rw [support_forced xs unique w d support equivalent i member]

theorem vacuous {A : Type} (xs : List A) (w : A → Nat) (bits : A → Bool) :
    0 ≤ value xs w bits := Nat.zero_le _

theorem impossible {A : Type} (xs : List A) (w : A → Nat) (d : Nat)
    (tooLarge : mass xs w < d) (bits : A → Bool) : ¬d ≤ value xs w bits := by
  have bound : value xs w bits ≤ mass xs w := mass_mono xs _ _ (by
    intro i _
    cases bits i <;> simp [indicator])
  omega

def signedLiteral {A : Type} (l : A × Bool) (bits : A → Bool) : Bool :=
  if l.2 then bits l.1 else !(bits l.1)
def signedHolds {A : Type} (cs : List (A × Bool)) (bits : A → Bool) : Prop :=
  ∃ l ∈ cs, signedLiteral l bits = true
def signedSupport {A : Type} [DecidableEq A] (cs : List (A × Bool)) : A → Bool :=
  fun i => cs.any (fun l => decide (l.1 = i))

theorem zero_value {A : Type} (xs : List A) (w : A → Nat) : value xs w (fun _ => false) = 0 :=
  mass_zero xs _ (fun _ _ => by simp [indicator])

theorem signed_positive {A : Type} (xs : List A) (w : A → Nat) (d : Nat) (positive : 0 < d)
    (cs : List (A × Bool)) (equivalent : ∀ bits, d ≤ value xs w bits ↔ signedHolds cs bits)
    (l : A × Bool) (member : l ∈ cs) : l.2 = true := by
  have rejected : ¬signedHolds cs (fun _ => false) := by
    intro accepted
    have reached := (equivalent (fun _ => false)).mpr accepted
    rw [zero_value] at reached
    omega
  cases sign : l.2
  · exact False.elim (rejected ⟨l,member,by simp [signedLiteral,sign]⟩)
  · rfl

theorem signed_support_semantics {A : Type} [DecidableEq A] (xs : List A) (cs : List (A × Bool))
    (covered : ∀ l ∈ cs, l.1 ∈ xs) (positive : ∀ l ∈ cs, l.2 = true) (bits : A → Bool) :
    signedHolds cs bits ↔ holds xs (signedSupport cs) bits := by
  constructor
  · rintro ⟨l,member,selected⟩
    have value : bits l.1 = true := by simpa [signedLiteral,positive l member] using selected
    exact ⟨l.1,covered l member,List.any_eq_true.mpr ⟨l,member,by simp⟩,value⟩
  · rintro ⟨i,_,supported,selected⟩
    obtain ⟨l,member,same⟩ := List.any_eq_true.mp supported
    have index : l.1 = i := of_decide_eq_true same
    exact ⟨l,member,by simpa [signedLiteral,positive l member,index] using selected⟩

theorem arbitrary_signed_necessary {A : Type} [DecidableEq A] (xs : List A) (unique : xs.Nodup)
    (w : A → Nat) (d : Nat) (positive : 0 < d) (cs : List (A × Bool))
    (covered : ∀ l ∈ cs, l.1 ∈ xs)
    (equivalent : ∀ bits, d ≤ value xs w bits ↔ signedHolds cs bits) :
    lightMass xs w d < d := by
  have signs := signed_positive xs w d positive cs equivalent
  exact necessary_light_bound xs unique w d (signedSupport cs)
    (fun bits => (equivalent bits).trans (signed_support_semantics xs cs covered signs bits))

theorem arbitrary_signed_occurrence_minimum {A : Type} [DecidableEq A] (xs : List A)
    (unique : xs.Nodup) (w : A → Nat) (d : Nat) (positive : 0 < d) (cs : List (A × Bool))
    (covered : ∀ l ∈ cs, l.1 ∈ xs)
    (equivalent : ∀ bits, d ≤ value xs w bits ↔ signedHolds cs bits) :
    (xs.filter (heavy w d)).length ≤ cs.length := by
  have signs := signed_positive xs w d positive cs equivalent
  have normalized_equivalence := fun bits =>
    (equivalent bits).trans (signed_support_semantics xs cs covered signs bits)
  have subset : xs.filter (heavy w d) ⊆ cs.map Prod.fst := by
    intro i member
    have source := List.mem_filter.mp member
    have forced := support_forced xs unique w d (signedSupport cs) normalized_equivalence i source.1
    have supported : signedSupport cs i = true := forced.trans source.2
    obtain ⟨l,inClause,same⟩ := List.any_eq_true.mp supported
    exact List.mem_map.mpr ⟨l,inClause,of_decide_eq_true same⟩
  have bound := List.Nodup.length_le_of_subset (unique.filter (heavy w d)) subset
  simpa only [List.length_map] using bound

end NPFormal.WeightedClause
