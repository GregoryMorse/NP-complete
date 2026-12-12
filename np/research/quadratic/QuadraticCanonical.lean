import QuadraticNormalize
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.QuadraticCanonical
open IntegerSums QuadraticMonomials QuadraticNormalize

theorem active_sum {n : Nat} (p : Polynomial n) (w : Fin n → Bool) (active : List (Key n))
    (unique : active.Nodup) (table : ∀ k, k.active w=decide (k∈active)) :
    eval p w=total active (coefficient p) := by
  induction p with
  | nil => exact (total_zero active _ (fun _ _ => rfl)).symm
  | cons term rest ih =>
    obtain ⟨k,c⟩ := term
    rw [coefficient_cons,total_add]
    change c*bit (k.active w)+eval rest w=_
    rw [ih,table]
    by_cases found : k∈active
    · rw [total_point _ unique _ found]
      simp [found,bit]
    · have zero : total active (delta k c)=0 := total_zero active _ (by
        intro i hi
        have neq : i≠k := fun eq => found (eq ▸ hi)
        simp [delta,neq])
      simp [found,bit,zero]

def zeroWord (n : Nat) : Fin n → Bool := fun _ => false

def oneWord {n : Nat} (i : Fin n) : Fin n → Bool := fun j => decide (j=i)

def twoWord {n : Nat} (p : Pair n) : Fin n → Bool := fun j => decide (j=p.first ∨ j=p.second)

theorem distinct_pair {n : Nat} (p : Pair n) : p.first≠p.second := by
  intro same
  exact Nat.lt_irrefl _ (same ▸ p.ordered)

theorem pair_ext {n : Nat} (a b : Pair n) (first : a.first=b.first) (second : a.second=b.second) : a=b := by
  cases a
  cases b
  simp_all

theorem zero_moment {n : Nat} (p : Polynomial n) : eval p (zeroWord n)=coefficient p .constant := by
  have observe := active_sum p (zeroWord n) [.constant] (by simp) (by intro k; cases k <;> simp [zeroWord])
  simpa [total] using observe

theorem one_moment {n : Nat} (p : Polynomial n) (i : Fin n) :
    eval p (oneWord i)=coefficient p .constant+coefficient p (.linear i) := by
  have observe := active_sum p (oneWord i) [.constant,.linear i] (by simp) (by
    intro k
    cases k with
    | constant => simp
    | linear j => simp [oneWord]
    | quadratic q =>
      simp [oneWord]
      intro same eq
      exact distinct_pair q (same.trans eq.symm))
  simpa [total] using observe

theorem two_quad {n : Nat} (p q : Pair n) :
    ((Key.quadratic q).active (twoWord p)=true) ↔ q=p := by
  simp only [active_quadratic,twoWord,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro ⟨first,second⟩
    rcases first with a|a <;> rcases second with b|b
    · exact (distinct_pair q (a.trans b.symm)).elim
    · exact pair_ext q p a b
    · have impossible := q.ordered
      rw [a,b] at impossible
      exact (Nat.not_lt_of_ge (Nat.le_of_lt p.ordered) impossible).elim
    · exact (distinct_pair q (a.trans b.symm)).elim
  · intro h
    subst q
    exact ⟨Or.inl rfl,Or.inr rfl⟩

theorem two_moment {n : Nat} (p : Polynomial n) (q : Pair n) :
    eval p (twoWord q)=coefficient p .constant+coefficient p (.linear q.first)+
      coefficient p (.linear q.second)+coefficient p (.quadratic q) := by
  have observe := active_sum p (twoWord q) [.constant,.linear q.first,.linear q.second,.quadratic q]
    (by simp [distinct_pair q]) (by
      intro k
      cases k with
      | constant => simp
      | linear j => simp [twoWord]
      | quadratic k =>
        apply Bool.eq_iff_iff.mpr
        rw [two_quad]
        simp)
  simpa [total,Int.add_assoc] using observe

theorem energy_determines_coefficients {n : Nat} (p q : Polynomial n)
    (same : ∀ w,eval p w=eval q w) : coefficient p=coefficient q := by
  have constant : coefficient p .constant=coefficient q .constant := by
    simpa only [zero_moment] using same (zeroWord n)
  have linear (i : Fin n) : coefficient p (.linear i)=coefficient q (.linear i) := by
    have e := same (oneWord i)
    rw [one_moment,one_moment,constant] at e
    omega
  funext k
  cases k with
  | constant => exact constant
  | linear i => exact linear i
  | quadratic r =>
    have e := same (twoWord r)
    rw [two_moment,two_moment,constant,linear r.first,linear r.second] at e
    omega

theorem nonzero_used {n : Nat} (p : Polynomial n) (k : Key n)
    (nonzero : coefficient p k≠0) : k∈p.map Prod.fst := by
  apply Classical.byContradiction
  intro absent
  apply nonzero
  unfold coefficient
  apply total_zero
  intro t ht
  have different : k≠t.1 := fun same => absent (List.mem_map.mpr ⟨t,ht,same.symm⟩)
  simp [delta,different]

def support {n : Nat} (p : Polynomial n) : List (Key n) :=
  (keys (orderedPairs p)).filter (fun k => decide (coefficient p k≠0))

theorem support_minimum {n : Nat} (p q : Polynomial n) (same : ∀ w,eval p w=eval q w) :
    (support p).length≤q.length := by
  have coefficients := energy_determines_coefficients p q same
  have unique : (support p).Nodup := (keys_nodup _ (ordered_pairs_nodup p)).filter _
  have count := unique.length_le_of_subset (l₂:=q.map Prod.fst) (by
    intro k member
    have nz := of_decide_eq_true (List.mem_filter.mp member).2
    exact nonzero_used q k (by rwa [← coefficients]))
  simpa only [List.length_map] using count

theorem quadratic_rows_minimum {n : Nat} (p q : Polynomial n) (same : ∀ w,eval p w=eval q w) :
    (pack p (orderedPairs p)).length≤(pairKeys q).length := by
  have count (qs : List (Pair n)) :
      (pack p qs).length=(qs.filter (fun k => decide (coefficient p (.quadratic k)≠0))).length := by
    induction qs with
    | nil => rfl
    | cons k ks ih =>
      by_cases zero : coefficient p (.quadratic k)=0 <;> simp [pack,zero] at ih ⊢ <;> exact ih
  rw [count]
  have unique := (ordered_pairs_nodup p).filter (fun k => decide (coefficient p (.quadratic k)≠0))
  apply List.Nodup.length_le_of_subset unique
  intro k hk
  have nz := of_decide_eq_true (List.mem_filter.mp hk).2
  rw [energy_determines_coefficients p q same] at nz
  obtain ⟨⟨j,c⟩,member,equal⟩ := List.mem_map.mp (nonzero_used q (.quadratic k) nz)
  change j=Key.quadratic k at equal
  subst j
  exact List.mem_filterMap.mpr ⟨(.quadratic k,c),member,rfl⟩

end NPFormal.QuadraticCanonical
