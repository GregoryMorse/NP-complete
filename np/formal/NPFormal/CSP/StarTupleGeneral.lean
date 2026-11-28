import NPFormal.CSP.StarTupleBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.FirstTrueStar

private theorem ordered_recover {k : Nat} (p b : StrictPair k)
    (atA atB : Fin k)
    (slots : (atA=p.val.1 ∧ atB=p.val.2) ∨ (atA=p.val.2 ∧ atB=p.val.1))
    (others : (atA=b.val.1 ∧ atB=b.val.2) ∨ (atA=b.val.2 ∧ atB=b.val.1)) :
    p=b := by
  apply Subtype.ext
  rcases slots with ⟨hi,hj⟩|⟨hi,hj⟩ <;> rcases others with ⟨gi,gj⟩|⟨gi,gj⟩
  · exact Prod.ext (hi.symm.trans gi) (hj.symm.trans gj)
  · have a := congrArg Fin.val (hi.symm.trans gi)
    have c := congrArg Fin.val (hj.symm.trans gj)
    have h := p.property
    have g := b.property
    omega
  · have a := congrArg Fin.val (hi.symm.trans gi)
    have c := congrArg Fin.val (hj.symm.trans gj)
    have h := p.property
    have g := b.property
    omega
  · exact Prod.ext (hj.symm.trans gj) (hi.symm.trans gi)

private theorem extra_allowed {k : Nat} (r : Star k)
    (falseRejected : ∀ l,¬ accepts r (fun _ => false) l)
    (p : StrictPair k) (label : Fin r.labels) (i : Fin k)
    (one : accepts r (singleton i) label) (two : accepts r (pairWord p.val.1 p.val.2) label) :
    otherPort p i≠i ∧ r.allows label (otherPort p i) true ∧
      ((i=p.val.1 ∧ otherPort p i=p.val.2) ∨ (i=p.val.2 ∧ otherPort p i=p.val.1)) := by
  have distinct : p.val.1≠p.val.2 := by
    intro equal
    have h := p.property
    rw [equal] at h
    exact Nat.lt_irrefl _ h
  rcases pair_slot r falseRejected _ _ label i one two with ⟨same,good⟩|⟨same,good⟩
  · simp [otherPort,same,Ne.symm distinct,good]
  · simp [otherPort,same,distinct,Ne.symm distinct,good]

private theorem meet_accepts {k : Nat} (r : Star k) (l : Fin r.labels) (a b : Fin k → Bool)
    (left : accepts r a l) (right : accepts r b l) :
    accepts r (fun i => a i && b i) l := by
  intro i
  cases yes : a i
  · simpa only [yes,Bool.false_and] using left i
  · simpa only [yes,Bool.true_and] using right i

private theorem pair_ne {k : Nat} (p : StrictPair k) : p.val.1≠p.val.2 :=
  fun same => (Nat.lt_irrefl p.val.2.val) (same ▸ p.property)

private theorem pair_contains {k : Nat} (p s : StrictPair k)
    (first : pairWord p.val.1 p.val.2 s.val.1=true)
    (second : pairWord p.val.1 p.val.2 s.val.2=true) : p=s := by
  simp only [pairWord,Bool.or_eq_true,beq_iff_eq] at first second
  rcases first with a|a <;> rcases second with b|b
  · exact False.elim (pair_ne s (a.trans b.symm))
  · exact ordered_recover p s _ _ (Or.inl ⟨a,b⟩) (Or.inl ⟨rfl,rfl⟩)
  · exact ordered_recover p s _ _ (Or.inr ⟨a,b⟩) (Or.inl ⟨rfl,rfl⟩)
  · exact False.elim (pair_ne s (a.trans b.symm))

private theorem meet_pair {k : Nat} (w : Fin k → Bool) (s : StrictPair k) (i : Fin k) :
    (w i && pairWord s.val.1 s.val.2 i)=
      (((i==s.val.1) && w s.val.1) || ((i==s.val.2) && w s.val.2)) := by
  by_cases first : i=s.val.1
  · subst i
    have no : (s.val.1==s.val.2)=false :=
      Bool.eq_false_iff.mpr (fun yes => pair_ne s (beq_iff_eq.mp yes))
    simp [pairWord,no]
  · by_cases second : i=s.val.2
    · subst i
      have no : (s.val.2==s.val.1)=false :=
        Bool.eq_false_iff.mpr (fun yes => first (beq_iff_eq.mp yes))
      simp [pairWord,no]
    · have no₁ : (i==s.val.1)=false :=
        Bool.eq_false_iff.mpr (fun yes => first (beq_iff_eq.mp yes))
      have no₂ : (i==s.val.2)=false :=
        Bool.eq_false_iff.mpr (fun yes => second (beq_iff_eq.mp yes))
      simp [pairWord,no₁,no₂]

/-- A label with no singleton anchor cannot accept distinct two-true rows.
    Their intersection would be empty or a singleton, and it is accepted
    because each label's relation is a product of coordinate supports. -/
theorem unanchored_pairs {k : Nat} (r : Star k) (rejectFalse : ∀ l,¬ accepts r (fun _ => false) l)
    (l : Fin r.labels) (noAnchor : ¬∃ i,accepts r (singleton i) l)
    (p s : StrictPair k) (left : accepts r (pairWord p.val.1 p.val.2) l)
    (right : accepts r (pairWord s.val.1 s.val.2) l) : p=s := by
  let w := pairWord p.val.1 p.val.2
  have joint := meet_accepts r l w (pairWord s.val.1 s.val.2) left right
  cases aa : w s.val.1 <;> cases bb : w s.val.2
  · have zero : (fun i => w i && pairWord s.val.1 s.val.2 i)=(fun _ => false) := by
      funext i; simp [meet_pair,aa,bb]
    rw [zero] at joint
    exact (rejectFalse l joint).elim
  · have one : (fun i => w i && pairWord s.val.1 s.val.2 i)=singleton s.val.2 := by
      funext i; simp [meet_pair,singleton,aa,bb]
    rw [one] at joint
    exact (noAnchor ⟨s.val.2,joint⟩).elim
  · have one : (fun i => w i && pairWord s.val.1 s.val.2 i)=singleton s.val.1 := by
      funext i; simp [meet_pair,singleton,aa,bb]
    rw [one] at joint
    exact (noAnchor ⟨s.val.1,joint⟩).elim
  · exact pair_contains p s aa bb

private def HasAnchor {k : Nat} (r : Star k) (l : Fin r.labels) : Prop :=
  ∃ i,accepts r (singleton i) l

noncomputable def chargedPort {k : Nat} (r : Star k) (l : Fin r.labels) (p : StrictPair k) : Fin k := by
  classical
  exact if h : HasAnchor r l then otherPort p (Classical.choose h) else p.val.1

private theorem charged_allowed {k : Nat} (r : Star k) (rejectFalse : ∀ l,¬ accepts r (fun _ => false) l)
    (l : Fin r.labels) (p : StrictPair k) (covers : accepts r (pairWord p.val.1 p.val.2) l) :
    r.allows l (chargedPort r l p) true := by
  classical
  by_cases one : HasAnchor r l
  · simpa only [chargedPort,dite_eq_left one] using
      (extra_allowed r rejectFalse p l _ (Classical.choose_spec one) covers).2.1
  · simpa [chargedPort,dite_eq_right one,pairWord] using covers p.val.1

private theorem charged_pair_eq {k : Nat} (r : Star k) (rejectFalse : ∀ l,¬ accepts r (fun _ => false) l)
    (l : Fin r.labels) (p s : StrictPair k) (left : accepts r (pairWord p.val.1 p.val.2) l)
    (right : accepts r (pairWord s.val.1 s.val.2) l)
    (same : chargedPort r l p=chargedPort r l s) : p=s := by
  classical
  by_cases one : HasAnchor r l
  · have aa := extra_allowed r rejectFalse p l _ (Classical.choose_spec one) left
    have bb := extra_allowed r rejectFalse s l _ (Classical.choose_spec one) right
    simp only [chargedPort,dite_eq_left one] at same
    have other := bb.2.2
    rw [← same] at other
    exact ordered_recover p s _ _ aa.2.2 other
  · exact unanchored_pairs r rejectFalse l one p s left right

private theorem charged_off_anchor {k : Nat} (r : Star k)
    (rejectFalse : ∀ l,¬ accepts r (fun _ => false) l)
    (l : Fin r.labels) (p : StrictPair k) (covers : accepts r (pairWord p.val.1 p.val.2) l)
    (i : Fin k) (single : accepts r (singleton i) l) : chargedPort r l p≠i := by
  classical
  have one : HasAnchor r l := ⟨i,single⟩
  have old := Classical.choose_spec one
  have same := shared_label r rejectFalse _ _ l old single
  have distinct := (extra_allowed r rejectFalse p l _ old covers).1
  simpa only [chargedPort,dite_eq_left one,same] using distinct

/-- The same entry minimum holds with no limit on the hidden domain.
    Baseline charges use singleton witnesses. Every pair needs distinct
    extra entries, even if it uses labels without singleton anchors. -/
theorem arbitrary_tuple_minimum {k : Nat} (r : Star k) (q : Nat)
    (rejectFalse : ∀ l,¬ accepts r (fun _ => false) l)
    (single : ∀ i,Fin q → Fiber r (singleton i))
    (singleInject : ∀ i,Function.Injective (single i))
    (doubled : ∀ p : StrictPair k,Fin q → Fiber r (pairWord p.val.1 p.val.2))
    (doubleInject : ∀ p,Function.Injective (doubled p)) :
    q*(k*k+k*(k-1)/2)≤(entries r).length := by
  classical
  let anchorLabel (p : Fin k × Fin q) := (single p.1 p.2).val
  have anchorsInjective : Function.Injective anchorLabel := by
    rintro ⟨i,a⟩ ⟨j,b⟩ equal
    change (single i a).val=(single j b).val at equal
    have same := shared_label r rejectFalse i j _ (single i a).property
      (by rw [equal]; exact (single j b).property)
    subst j
    exact Prod.ext rfl (singleInject i (Subtype.ext equal))
  let base : (Fin k × Fin q) × Fin k → Entry k r.labels :=
    fun p => ((anchorLabel p.1,p.2),singleton p.1.1 p.2)
  let pairLabel (p : StrictPair k × Fin q) := (doubled p.1 p.2).val
  let extra : StrictPair k × Fin q → Entry k r.labels :=
    fun p => ((pairLabel p,chargedPort r (pairLabel p) p.1),true)
  have baseInjective : Function.Injective base := by
    rintro ⟨a,i⟩ ⟨b,j⟩ same
    exact Prod.ext (anchorsInjective (congrArg (fun e : Entry k r.labels => e.1.1) same))
      (congrArg (fun e : Entry k r.labels => e.1.2) same)
  have extraInjective : Function.Injective extra := by
    rintro ⟨p,i⟩ ⟨s,j⟩ equal
    let l := pairLabel (p,i)
    have sameLabel : l=pairLabel (s,j) := congrArg (fun e : Entry k r.labels => e.1.1) equal
    have samePort : chargedPort r l p=chargedPort r (pairLabel (s,j)) s :=
      congrArg (fun e : Entry k r.labels => e.1.2) equal
    have acceptsOther : accepts r (pairWord s.val.1 s.val.2) l := by
      rw [sameLabel]; exact (doubled s j).property
    rw [← sameLabel] at samePort
    have same := charged_pair_eq r rejectFalse l p s (doubled p i).property acceptsOther samePort
    subst s
    exact Prod.ext rfl (doubleInject p (Subtype.ext sameLabel))
  let baseWorlds := ((finEnumeration k).product (finEnumeration q)).product (finEnumeration k)
  let pairWorlds := (strictPairs k).product (finEnumeration q)
  let chosen := baseWorlds.values.map base ++ pairWorlds.values.map extra
  have noDuplicates : chosen.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨baseWorlds.nodup.map _ (fun _ _ ne same => ne (baseInjective same)),
      pairWorlds.nodup.map _ (fun _ _ ne same => ne (extraInjective same)),?_⟩
    intro b present e selected same
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp present
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp selected
    have sameLabel : anchorLabel u.1=pairLabel v := congrArg (fun t : Entry k r.labels => t.1.1) same
    have samePort : u.2=chargedPort r (pairLabel v) v.1 := congrArg (fun t : Entry k r.labels => t.1.2) same
    have sameBit : singleton u.1.1 u.2=true := congrArg (fun t : Entry k r.labels => t.2) same
    have h : accepts r (singleton u.1.1) (pairLabel v) := by
      rw [← sameLabel]; exact (single u.1.1 u.1.2).property
    have off := charged_off_anchor r rejectFalse (pairLabel v) v.1 (doubled v.1 v.2).property u.1.1 h
    rw [singleton,samePort,beq_iff_eq] at sameBit
    exact off sameBit
  have included : chosen ⊆ entries r := by
    intro e found
    rcases List.mem_append.mp found with first|second
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp first
      exact (mem_entries r _).mpr ((single u.1.1 u.1.2).property u.2)
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp second
      exact (mem_entries r _).mpr
        (charged_allowed r rejectFalse (pairLabel v) v.1 (doubled v.1 v.2).property)
  have lower := noDuplicates.length_le_of_subset included
  simpa only [chosen,baseWorlds,pairWorlds,List.length_append,List.length_map,Enumeration.product_length,
    strictPairs_length,finEnumeration,List.length_finRange,Nat.mul_add,Nat.mul_comm,Nat.mul_assoc,
    Nat.mul_left_comm] using lower

theorem decision_arbitrary_tuples {k : Nat} (r : Star k)
    (rejectFalse : ∀ l,¬ accepts r (fun _ => false) l)
    (single : ∀ i,Nonempty (Fiber r (singleton i)))
    (doubled : ∀ p : StrictPair k,Nonempty (Fiber r (pairWord p.val.1 p.val.2))) :
    k*k+k*(k-1)/2≤(entries r).length := by
  have finOne {A : Type} (a : A) : Function.Injective (fun _ : Fin 1 => a) :=
    fun i j _ => Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
  simpa only [Nat.one_mul] using arbitrary_tuple_minimum r 1 rejectFalse
    (fun i _ => Classical.choice (single i)) (fun i => finOne _)
    (fun p _ => Classical.choice (doubled p)) (fun p => finOne _)

theorem uniform_arbitrary_tuples {k : Nat} (r : Star k) (q : Nat)
    (rejectFalse : ∀ l,¬ accepts r (fun _ => false) l)
    (single : ∀ i,WitnessEquiv (Fin q) (Fiber r (singleton i)))
    (doubled : ∀ p : StrictPair k,WitnessEquiv (Fin q) (Fiber r (pairWord p.val.1 p.val.2))) :
    q*(k*k+k*(k-1)/2)≤(entries r).length :=
  arbitrary_tuple_minimum r q rejectFalse (fun i => (single i).encode)
    (fun i _ _ equal => (single i).encode_injective equal)
    (fun p => (doubled p).encode) (fun p _ _ equal => (doubled p).encode_injective equal)

end NPFormal.FirstTrueStar
