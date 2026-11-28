import NPFormal.CSP.FirstTrueStar
import NPFormal.FinitePairCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.FirstTrueStar

abbrev StrictPair (k : Nat) := {p : Fin k × Fin k // p.1.val<p.2.val}

private theorem pair_nodup (k : Nat) : (PermutationMatrix.pairs k).Nodup := by
  unfold PermutationMatrix.pairs
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro a _
    exact ((List.nodup_finRange k).filter _).map _ (fun b c neq eq => neq (congrArg Prod.snd eq))
  · apply (List.nodup_finRange k).imp
    intro a b different x inA y inB equal
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp inA
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp inB
    exact different (congrArg Prod.fst equal)

def strictPairs (k : Nat) : Enumeration (StrictPair k) where
  values := (PermutationMatrix.pairs k).pmap (fun p member =>
    ⟨p,(PermutationMatrix.mem_pairs k p.1 p.2).mp member⟩) (fun _ => id)
  nodup := by
    apply (List.pairwise_pmap _).mpr
    apply (pair_nodup k).imp_of_mem
    intro a b _ _ different _ _ equal
    exact different (congrArg Subtype.val equal)
  complete p := List.mem_pmap.mpr ⟨p.val,(PermutationMatrix.mem_pairs k _ _).mpr p.property,Subtype.ext rfl⟩

theorem strictPairs_length (k : Nat) : (strictPairs k).values.length=k*(k-1)/2 := by
  unfold strictPairs
  rw [List.length_pmap,FinitePairCounts.pairs_length]

noncomputable def anchor {k : Nat} (r : Star k)
    (anchored : ∀ l : Fin r.labels,∃ i,accepts r (singleton i) l) (l : Fin r.labels) : Fin k :=
  Classical.choose (anchored l)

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

def otherPort {k : Nat} (p : StrictPair k) (i : Fin k) : Fin k :=
  if i=p.val.1 then p.val.2 else p.val.1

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

abbrev Entry (k labels : Nat) := (Fin labels × Fin k) × Bool

def entryUniverse (k labels : Nat) : Enumeration (Entry k labels) :=
  ((finEnumeration labels).product (finEnumeration k)).product BooleanGadgets.boolEnumeration

noncomputable def entries {k : Nat} (r : Star k) : List (Entry k r.labels) := by
  classical
  exact (entryUniverse k r.labels).values.filter (fun e => decide (r.allows e.1.1 e.1.2 e.2))

theorem mem_entries {k : Nat} (r : Star k) (e : Entry k r.labels) :
    e ∈ entries r ↔ r.allows e.1.1 e.1.2 e.2 := by
  classical
  simp [entries,(entryUniverse k r.labels).complete e]

/-- At the uniform label minimum, each pair needs q distinct entries
    beyond the one-per-label-per-port singleton baseline. -/
theorem tuple_minimum {k : Nat} (r : Star k) (q : Nat) (positive : 0<q)
    (minimal : r.labels=k*q)
    (falseRejected : ∀ l,¬ accepts r (fun _ => false) l)
    (single : ∀ i,WitnessEquiv (Fin q) (Fiber r (singleton i)))
    (cover : ∀ p : StrictPair k,Fin q → Fiber r (pairWord p.val.1 p.val.2))
    (distinct : ∀ p,Function.Injective (cover p)) :
    q*(k*k+k*(k-1)/2)≤(entries r).length := by
  classical
  let hasAnchor := minimum_labels_anchored r q positive minimal falseRejected single
  let atPort := anchor r hasAnchor
  have anchored (l : Fin r.labels) : accepts r (singleton (atPort l)) l :=
    Classical.choose_spec (hasAnchor l)
  let allBase := (finEnumeration r.labels).product (finEnumeration k)
  let baseline : Fin r.labels × Fin k → Entry k r.labels :=
    fun p => (p,singleton (atPort p.1) p.2)
  let selects := fun p : StrictPair k × Fin q => cover p.1 p.2
  let extra : StrictPair k × Fin q → Entry k r.labels := fun p =>
    (((selects p).val,otherPort p.1 (atPort (selects p).val)),true)
  have good (p : StrictPair k × Fin q) :=
    extra_allowed r falseRejected p.1 (selects p).val _ (anchored _) (selects p).property
  have extraInjective : Function.Injective extra := by
    rintro ⟨p,i⟩ ⟨s,j⟩ equal
    have eqLabel : (selects (p,i)).val=(selects (s,j)).val :=
      congrArg (fun e : Entry k r.labels => e.1.1) equal
    have eqPort : otherPort p (atPort (selects (p,i)).val)=
        otherPort s (atPort (selects (s,j)).val) :=
      congrArg (fun e : Entry k r.labels => e.1.2) equal
    have info : (atPort (selects (s,j)).val=s.val.1 ∧
        otherPort s (atPort (selects (s,j)).val)=s.val.2) ∨
        (atPort (selects (s,j)).val=s.val.2 ∧
        otherPort s (atPort (selects (s,j)).val)=s.val.1) := (good (s,j)).2.2
    rw [← eqPort,← eqLabel] at info
    have same := ordered_recover p s _ _ (good (p,i)).2.2 info
    subst s
    exact Prod.ext rfl (distinct p (Subtype.ext eqLabel))
  let allExtra := (strictPairs k).product (finEnumeration q)
  let candidates := allBase.values.map baseline ++ allExtra.values.map extra
  have noDuplicates : candidates.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨allBase.nodup.map _ (fun _ _ ne same => ne (congrArg Prod.fst same)),
      allExtra.nodup.map _ (fun _ _ ne same => ne (extraInjective same)),?_⟩
    intro bEntry old sEntry new equal
    obtain ⟨b,_,sameBase⟩ := List.mem_map.mp old
    obtain ⟨s,_,sameExtra⟩ := List.mem_map.mp new
    have same := sameBase.trans (equal.trans sameExtra.symm)
    have baseLabel := congrArg (fun t : Entry k r.labels => t.1.1) same
    have basePort := congrArg (fun t : Entry k r.labels => t.1.2) same
    have baseValue := congrArg (fun t : Entry k r.labels => t.2) same
    change b.1=(selects s).val at baseLabel
    change b.2=otherPort s.1 (atPort (selects s).val) at basePort
    change (b.2==atPort b.1)=true at baseValue
    rw [baseLabel,basePort,beq_iff_eq] at baseValue
    exact (good s).1 baseValue
  have included : candidates ⊆ entries r := by
    intro e seen
    rcases List.mem_append.mp seen with old|new
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp old
      exact (mem_entries r _).mpr (anchored p.1 p.2)
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp new
      exact (mem_entries r _).mpr (good p).2.1
  have count := noDuplicates.length_le_of_subset included
  simpa only [candidates,List.length_append,List.length_map,allBase,allExtra,Enumeration.product_length,
    strictPairs_length,finEnumeration,List.length_finRange,minimal,Nat.mul_add,
    Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using count

theorem uniform_tuple_minimum {k : Nat} (r : Star k) (q : Nat) (positive : 0<q)
    (minimal : r.labels=k*q)
    (falseRejected : ∀ l,¬ accepts r (fun _ => false) l)
    (single : ∀ i,WitnessEquiv (Fin q) (Fiber r (singleton i)))
    (cover : ∀ p : StrictPair k,WitnessEquiv (Fin q) (Fiber r (pairWord p.val.1 p.val.2))) :
    q*(k*k+k*(k-1)/2)≤(entries r).length :=
  tuple_minimum r q positive minimal falseRejected single (fun p => (cover p).encode)
    (fun p _ _ same => (cover p).encode_injective same)

theorem decision_tuple_minimum {k : Nat} (r : Star k) (minimal : r.labels=k)
    (falseRejected : ∀ l,¬ accepts r (fun _ => false) l)
    (single : ∀ i,Nonempty (Fiber r (singleton i)))
    (cover : ∀ p : StrictPair k,Nonempty (Fiber r (pairWord p.val.1 p.val.2))) :
    k*k+k*(k-1)/2≤(entries r).length := by
  have lower := tuple_minimum r 1 (by decide) (by simpa using minimal) falseRejected
    (decisionSingletons r minimal falseRejected single)
    (fun p _ => Classical.choice (cover p))
    (fun _ a b _ => Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega))
  simpa only [Nat.one_mul] using lower

private def baselineEntry {k q : Nat} (positive : 0<q) (p : Fin (k*q) × Fin k) :
    Entry k (k*q) :=
  (p,singleton ((WitnessEquiv.finProduct k q positive).decode p.1).1 p.2)

private def upperEntry {k q : Nat} (positive : 0<q) (p : StrictPair k × Fin q) :
    Entry k (k*q) :=
  (((WitnessEquiv.finProduct k q positive).encode (p.1.val.1,p.2),p.1.val.2),true)

theorem cloned_tuple_upper (k q : Nat) (positive : 0<q) :
    (entries (clone k q positive)).length≤q*(k*k+k*(k-1)/2) := by
  let codes := WitnessEquiv.finProduct k q positive
  let allBase := (finEnumeration (k*q)).product (finEnumeration k)
  let allExtra := (strictPairs k).product (finEnumeration q)
  let candidates := allBase.values.map (baselineEntry positive) ++ allExtra.values.map (upperEntry positive)
  have included : entries (clone k q positive) ⊆ candidates := by
    rintro ⟨⟨label,port⟩,value⟩ contained
    let first := (codes.decode label).1
    let tag := (codes.decode label).2
    have accepted := (mem_entries _ _).mp contained
    change allows first port value at accepted
    have baseline (same : value=(port==first)) :
        ((label,port),value)∈(allBase.values.map (baselineEntry positive)) :=
      List.mem_map.mpr ⟨(label,port),allBase.complete _, by
        change ((label,port),(port==first))=((label,port),value)
        rw [same]⟩
    apply List.mem_append.mpr
    by_cases earlier : port<first
    · have isFalse : value=false := by simpa only [allows,ite_eq_left earlier] using accepted
      have notEqual : port≠first := fun h => (Nat.lt_irrefl first.val) (h ▸ earlier)
      exact Or.inl (baseline (isFalse.trans (Bool.eq_false_iff.mpr (fun y => notEqual (beq_iff_eq.mp y))).symm))
    · by_cases same : port=first
      · have isTrue : value=true := by simpa only [allows,ite_eq_right earlier,ite_eq_left same] using accepted
        exact Or.inl (baseline (by simpa [same] using isTrue))
      · by_cases kind : value=false
        · exact Or.inl (baseline (kind.trans (Bool.eq_false_iff.mpr (fun y => same (beq_iff_eq.mp y))).symm))
        · have later : first.val<port.val := by
            have notSame : port.val≠first.val := fun eq => same (Fin.ext eq)
            change ¬port.val<first.val at earlier
            omega
          apply Or.inr
          have isTrue : value=true := by cases value <;> simp_all
          rw [isTrue]
          refine List.mem_map.mpr ⟨(⟨(first,port),later⟩,tag),allExtra.complete _,?_⟩
          change ((codes.encode (first,tag),port),true)=((label,port),true)
          exact congrArg (fun l => ((l,port),true)) (codes.encode_decode label)
  have unique : (entries (clone k q positive)).Nodup := (entryUniverse k (k*q)).nodup.filter _
  have count := unique.length_le_of_subset included
  change _≤((allBase.values.map (baselineEntry positive)) ++ (allExtra.values.map (upperEntry positive))).length at count
  rw [List.length_append,List.length_map,List.length_map] at count
  simpa only [allBase,allExtra,Enumeration.product_length,
    strictPairs_length,finEnumeration,List.length_finRange,Nat.mul_add,
    Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using count

def cloneIndex {k : Nat} (w : Fin k → Bool) (q : Nat) (positive : 0<q)
    (hot : ∃ i,w i=true) : WitnessEquiv (Fin q) (Fiber (clone k q positive) w) :=
  (WitnessEquiv.mk (fun t => ((),t)) Prod.snd (fun _ => rfl)
    (fun p => by cases p with | mk u t => cases u; rfl)).trans
      (cloneWitnesses w q positive hot).symm

theorem cloned_tuple_count (k q : Nat) (positive : 0<q) :
    (entries (clone k q positive)).length=q*(k*k+k*(k-1)/2) := by
  have lower := uniform_tuple_minimum (clone k q positive) q positive rfl
    (fun label valid => rejected _ (fun _ => rfl)
      ((clonedFiber (fun _ => false) q positive).encode ⟨label,valid⟩).1)
    (fun i => cloneIndex (singleton i) q positive ⟨i,by simp [singleton]⟩)
    (fun p => cloneIndex (pairWord p.val.1 p.val.2) q positive ⟨p.val.1,by simp [pairWord]⟩)
  exact Nat.le_antisymm (cloned_tuple_upper k q positive) lower

end NPFormal.FirstTrueStar
