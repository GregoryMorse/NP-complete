import NPFormal.GridSelection
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.FirstTrueStar

/-- Binary constraints incident to one hidden value. Every hidden value
    permits a direct product of Boolean coordinate sets. -/
structure Star (k : Nat) where
  labels : Nat
  allows : Fin labels → Fin k → Bool → Prop

def accepts {k : Nat} (r : Star k) (w : Fin k → Bool) (label : Fin r.labels) : Prop :=
  ∀ i,r.allows label i (w i)

def Fiber {k : Nat} (r : Star k) (w : Fin k → Bool) :=
  {label : Fin r.labels // accepts r w label}

def singleton {k : Nat} (i : Fin k) (j : Fin k) : Bool := j==i

theorem finite_injection {n m : Nat} (f : Fin n → Fin m)
    (injective : Function.Injective f) : n≤m := by
  have distinct : ((List.finRange n).map f).Nodup :=
    (List.nodup_finRange n).map f (fun _ _ ne same => ne (injective same))
  have bound := distinct.length_le_of_subset (l₂:=List.finRange m) (fun j _ => List.mem_finRange j)
  simpa only [List.length_map,List.length_finRange] using bound

theorem finite_surjection {n m : Nat} (f : Fin n → Fin m) (injective : Function.Injective f)
    (same : m=n) (l : Fin m) : ∃ code,f code=l := by
  let images := (List.finRange n).map f
  have unique : images.Nodup := (List.nodup_finRange _).map f
    (fun _ _ nonEqual equal => nonEqual (injective equal))
  have present : l∈images := by
    by_cases yes : l∈images
    · exact yes
    · have spare : (l::images).Nodup := List.nodup_cons.mpr ⟨yes,unique⟩
      have full := spare.length_le_of_subset (l₂:=List.finRange m) (fun j _ => List.mem_finRange j)
      simp only [images,List.length_cons,List.length_map,List.length_finRange,same] at full
      omega
  obtain ⟨code,_,equal⟩ := List.mem_map.mp present
  exact ⟨code,equal⟩

theorem shared_label {k : Nat} (r : Star k) (falseRejected : ∀ l, ¬ accepts r (fun _ => false) l)
    (a b : Fin k) (l : Fin r.labels) (first : accepts r (singleton a) l)
    (second : accepts r (singleton b) l) : a=b := by
  by_cases equal : a=b
  · exact equal
  · exfalso
    apply falseRejected l
    intro i
    by_cases belongs : i=a
    · subst i
      have value : (a==b)=false := Bool.eq_false_iff.mpr (fun yes => equal (beq_iff_eq.mp yes))
      simpa only [singleton,value] using second a
    · have value : (i==a)=false := Bool.eq_false_iff.mpr (fun yes => belongs (beq_iff_eq.mp yes))
      simpa only [singleton,value] using first i

theorem decision_minimum {k : Nat} (r : Star k)
    (falseRejected : ∀ l, ¬ accepts r (fun _ => false) l)
    (covers : ∀ a, Nonempty (Fiber r (singleton a))) : k≤r.labels := by
  let label := fun a => (Classical.choice (covers a)).val
  apply finite_injection label
  intro a b same
  have left := (Classical.choice (covers a)).property
  have right := (Classical.choice (covers b)).property
  change label a=label b at same
  exact shared_label r falseRejected a b (label a) left (by rw [same]; exact right)

private def singletonCode {k : Nat} (r : Star k) (q : Nat) (positive : 0<q)
    (cover : ∀ i, WitnessEquiv (Fin q) (Fiber r (singleton i))) (a : Fin (k*q)) : Fin r.labels :=
  let pair := (WitnessEquiv.finProduct k q positive).decode a
  ((cover pair.1).encode pair.2).val

private theorem singletonCode_injective {k : Nat} (r : Star k) (q : Nat) (positive : 0<q)
    (falseRejected : ∀ l, ¬ accepts r (fun _ => false) l)
    (cover : ∀ i, WitnessEquiv (Fin q) (Fiber r (singleton i))) :
    Function.Injective (singletonCode r q positive cover) := by
  let packing := WitnessEquiv.finProduct k q positive
  intro a b equal
  have inject : ∀ (u v : Fin k × Fin q),
      ((cover u.1).encode u.2).val=((cover v.1).encode v.2).val → u=v := by
    rintro ⟨x,s⟩ ⟨y,t⟩ labels
    change ((cover x).encode s).val=((cover y).encode t).val at labels
    have first := ((cover x).encode s).property
    have second := ((cover y).encode t).property
    have same : x=y := shared_label r falseRejected _ _ _ first (by rw [labels]; exact second)
    subst y
    exact Prod.ext rfl ((cover x).encode_injective (Subtype.ext labels))
  exact packing.symm.encode_injective (inject _ _ equal)

theorem uniform_minimum {k : Nat} (r : Star k) (q : Nat) (positive : 0<q)
    (falseRejected : ∀ l, ¬ accepts r (fun _ => false) l)
    (cover : ∀ i, WitnessEquiv (Fin q) (Fiber r (singleton i))) : k*q≤r.labels :=
  finite_injection (singletonCode r q positive cover)
    (singletonCode_injective r q positive falseRejected cover)

/-- At the label minimum each available label supports a singleton.
    Counting both collections in the same bounded finite universe
    promotes the injection to a surjection. -/
theorem minimum_labels_anchored {k : Nat} (r : Star k) (q : Nat) (positive : 0<q)
    (minimum : r.labels=k*q)
    (falseRejected : ∀ l, ¬ accepts r (fun _ => false) l)
    (cover : ∀ i, WitnessEquiv (Fin q) (Fiber r (singleton i))) :
    ∀ l : Fin r.labels, ∃ i,accepts r (singleton i) l := by
  let maps := singletonCode r q positive cover
  have inject : Function.Injective maps := singletonCode_injective r q positive falseRejected cover
  intro l
  obtain ⟨code,equal⟩ := finite_surjection maps inject minimum l
  let selected := (WitnessEquiv.finProduct k q positive).decode code
  have accepted := ((cover selected.1).encode selected.2).property
  change ((cover selected.1).encode selected.2).val=l at equal
  rw [equal] at accepted
  exact ⟨selected.1,accepted⟩

noncomputable def decisionSingletons {k : Nat} (r : Star k) (minimum : r.labels=k)
    (falseRejected : ∀ l,¬ accepts r (fun _ => false) l)
    (covers : ∀ i,Nonempty (Fiber r (singleton i))) (i : Fin k) :
    WitnessEquiv (Fin 1) (Fiber r (singleton i)) := by
  let keeps := fun a => Classical.choice (covers a)
  let label := fun a => (keeps a).val
  have inject : Function.Injective label := by
    intro a b equal
    exact shared_label r falseRejected a b (label a) (keeps a).property
      (by rw [equal]; exact (keeps b).property)
  refine ⟨fun _ => keeps i,fun _ => 0,fun t => Fin.ext (by have := t.isLt; omega),?_⟩
  intro y
  obtain ⟨a,same⟩ := finite_surjection label inject minimum y.val
  have selected : a=i :=
    shared_label r falseRejected a i (label a) (keeps a).property (by rw [same]; exact y.property)
  subst a
  exact Subtype.ext same

theorem anchor_forces_true {k : Nat} (r : Star k) (falseRejected : ∀ l, ¬ accepts r (fun _ => false) l)
    (label : Fin r.labels) (i : Fin k) (anchor : accepts r (singleton i) label)
    (word : Fin k → Bool) (good : accepts r word label) : word i=true := by
  cases state : word i with
  | true => rfl
  | false =>
    exfalso
    apply falseRejected label
    intro j
    by_cases same : j=i
    · subst j
      simpa only [state] using good i
    · have value : (j==i)=false := Bool.eq_false_iff.mpr (fun yes => same (beq_iff_eq.mp yes))
      simpa only [singleton,value] using anchor j

def pairWord {k : Nat} (first second : Fin k) (i : Fin k) : Bool :=
  (i==first) || (i==second)

theorem pair_slot {k : Nat} (r : Star k) (falseRejected : ∀ l, ¬ accepts r (fun _ => false) l)
    (i j : Fin k) (label : Fin r.labels) (anchor : Fin k)
    (once : accepts r (singleton anchor) label) (twice : accepts r (pairWord i j) label) :
    (anchor=i ∧ r.allows label j true) ∨ (anchor=j ∧ r.allows label i true) := by
  have anchored := anchor_forces_true r falseRejected label anchor once (pairWord i j) twice
  simp only [pairWord,Bool.or_eq_true,beq_iff_eq] at anchored
  rcases anchored with atI|atJ
  · exact Or.inl ⟨atI,by simpa [pairWord] using twice j⟩
  · exact Or.inr ⟨atJ,by simpa [pairWord] using twice i⟩

def allows {k : Nat} (first port : Fin k) (value : Bool) : Prop :=
  if port<first then value=false else if port=first then value=true else True

def exact (k : Nat) : Star k := ⟨k,allows⟩

theorem first_iff {k : Nat} (w : Fin k → Bool) (i : Fin k) :
    accepts (exact k) w i ↔ w i=true ∧ ∀ j,w j=true → i≤j := by
  constructor
  · intro good
    have selected : w i=true := by simpa [exact,allows] using good i
    refine ⟨selected,fun j yes => ?_⟩
    by_cases earlier : j<i
    · have no : w j=false := by simpa [exact,allows,earlier] using good j
      exact False.elim (Bool.false_ne_true (no.symm.trans yes))
    · exact Nat.le_of_not_gt earlier
  · rintro ⟨yes,first⟩ j
    change allows i j (w j)
    by_cases earlier : j<i
    · simp only [allows,ite_eq_left earlier]
      apply Bool.eq_false_iff.mpr
      intro hot
      exact (Nat.not_le_of_gt earlier) (first j hot)
    · by_cases same : j=i
      · subst j
        simp [allows,yes]
      · simp [allows,earlier,same]

theorem exact_unique {k : Nat} {w : Fin k → Bool} (a b : Fiber (exact k) w) : a=b := by
  have aFirst := (first_iff w a.val).mp a.property
  have bFirst := (first_iff w b.val).mp b.property
  apply Subtype.ext
  exact Fin.ext (Nat.le_antisymm (aFirst.2 _ bFirst.1) (bFirst.2 _ aFirst.1))

def exactWitnesses {k : Nat} (w : Fin k → Bool) (positive : ∃ i,w i=true) :
    WitnessEquiv Unit (Fiber (exact k) w) :=
  let i := GridSelection.earliest w positive
  let result : Fiber (exact k) w := ⟨i.val,(first_iff w i.val).mpr i.property⟩
  ⟨fun _ => result,fun _ => (),fun u => by cases u; rfl,exact_unique result⟩

theorem rejected {k : Nat} (w : Fin k → Bool) (falseWord : ∀ i,w i=false) (t : Fiber (exact k) w) : False :=
  Bool.false_ne_true ((falseWord t.val).symm.trans ((first_iff w t.val).mp t.property).1)

def clone (k q : Nat) (positive : 0<q) : Star k :=
  ⟨k*q,fun t i value => allows ((WitnessEquiv.finProduct k q positive).decode t).1 i value⟩

def clonedFiber {k : Nat} (w : Fin k → Bool) (q : Nat) (positive : 0<q) :
    WitnessEquiv (Fiber (clone k q positive) w) (Fiber (exact k) w × Fin q) where
  encode t :=
    let labels := (WitnessEquiv.finProduct k q positive).decode t.val
    (⟨labels.1,t.property⟩,labels.2)
  decode p := ⟨(WitnessEquiv.finProduct k q positive).encode (p.1.val,p.2),by
    change accepts (exact k) w ((WitnessEquiv.finProduct k q positive).decode
      ((WitnessEquiv.finProduct k q positive).encode (p.1.val,p.2))).1
    rw [(WitnessEquiv.finProduct k q positive).decode_encode]
    exact p.1.property⟩
  decode_encode t := Subtype.ext ((WitnessEquiv.finProduct k q positive).encode_decode t.val)
  encode_decode p := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((WitnessEquiv.finProduct k q positive).decode_encode (p.1.val,p.2))
    · exact congrArg (fun t : Fin k × Fin q => t.2)
        ((WitnessEquiv.finProduct k q positive).decode_encode (p.1.val,p.2))

def cloneWitnesses {k : Nat} (w : Fin k → Bool) (q : Nat) (positive : 0<q)
    (hot : ∃ i,w i=true) : WitnessEquiv (Fiber (clone k q positive) w) (Unit × Fin q) :=
  (clonedFiber w q positive).trans ((exactWitnesses w hot).symm.product (WitnessEquiv.refl _))

end NPFormal.FirstTrueStar
