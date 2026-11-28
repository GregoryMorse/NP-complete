import NPFormal.FiniteRegions
set_option linter.unusedSimpArgs false
namespace NPFormal.FourSetCuts
open FiniteRegions

def code (p q r s : Bool) : Nat :=
  (if p then 1 else 0) + (if q then 2 else 0) + (if r then 4 else 0) + (if s then 8 else 0)

def pattern {A : Type} (p q r s : A → Bool) (x : A) : Nat := code (p x) (q x) (r x) (s x)

def atom {A : Type} (xs : List A) (p q r s : A → Bool) (mask : Nat) :=
  card xs (fun x => pattern p q r s x == mask)

theorem budget_table : ∀ p q r s : Bool,
    let v := fun mask => indicator (code p q r s == mask)
    indicator p+indicator q+indicator r+indicator s = indicator (p || q || r || s) +
      (v 3+v 5+v 6+v 9+v 10+v 12)+2*(v 7+v 11+v 13+v 14)+3*v 15 := by decide +kernel

theorem cut_table : ∀ p q r s : Bool,
    let v := fun mask => indicator (code p q r s == mask)
    indicator (p && (q || r || s)) = v 3+v 5+v 9+v 7+v 11+v 13+v 15 ∧
    indicator (q && (p || r || s)) = v 3+v 6+v 10+v 7+v 11+v 14+v 15 ∧
    indicator (r && (p || q || s)) = v 5+v 6+v 12+v 7+v 13+v 14+v 15 ∧
    indicator (s && (p || q || r)) = v 9+v 10+v 12+v 11+v 13+v 14+v 15 ∧
    indicator ((p || q) && (r || s)) = v 5+v 6+v 9+v 10+v 7+v 11+v 13+v 14+v 15 ∧
    indicator ((p || r) && (q || s)) = v 3+v 6+v 9+v 12+v 7+v 11+v 13+v 14+v 15 ∧
    indicator ((p || s) && (q || r)) = v 3+v 5+v 10+v 12+v 7+v 11+v 13+v 14+v 15 := by decide +kernel

/-- A four-set support has exactly this much repeated membership. -/
theorem membership_budget {A : Type} (xs : List A) (p q r s : A → Bool) :
    let v := atom xs p q r s
    card xs p + card xs q + card xs r + card xs s =
      card xs (fun x => p x || q x || r x || s x) +
        (v 3+v 5+v 6+v 9+v 10+v 12) + 2*(v 7+v 11+v 13+v 14) + 3*v 15 := by
  have h := mass_congr xs _ _ (fun x => budget_table (p x) (q x) (r x) (s x))
  simp only [mass_add,mass_mul] at h
  simpa only [atom,card_mass,pattern] using h

/-- The seven nontrivial unordered clause cuts, expressed in support atoms. -/
theorem cut_expansions {A : Type} (xs : List A) (p q r s : A → Bool) :
    let v := atom xs p q r s
    card xs (fun x => p x && (q x || r x || s x)) = v 3+v 5+v 9+v 7+v 11+v 13+v 15 ∧
    card xs (fun x => q x && (p x || r x || s x)) = v 3+v 6+v 10+v 7+v 11+v 14+v 15 ∧
    card xs (fun x => r x && (p x || q x || s x)) = v 5+v 6+v 12+v 7+v 13+v 14+v 15 ∧
    card xs (fun x => s x && (p x || q x || r x)) = v 9+v 10+v 12+v 11+v 13+v 14+v 15 ∧
    card xs (fun x => (p x || q x) && (r x || s x)) = v 5+v 6+v 9+v 10+v 7+v 11+v 13+v 14+v 15 ∧
    card xs (fun x => (p x || r x) && (q x || s x)) = v 3+v 6+v 9+v 12+v 7+v 11+v 13+v 14+v 15 ∧
    card xs (fun x => (p x || s x) && (q x || r x)) = v 3+v 5+v 10+v 12+v 7+v 11+v 13+v 14+v 15 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have h := mass_congr xs _ _ (fun x => (cut_table (p x) (q x) (r x) (s x)).1)
    simp only [mass_add] at h
    simpa only [atom,card_mass,pattern] using h
  · have h := mass_congr xs _ _ (fun x => (cut_table (p x) (q x) (r x) (s x)).2.1)
    simp only [mass_add] at h
    simpa only [atom,card_mass,pattern] using h
  · have h := mass_congr xs _ _ (fun x => (cut_table (p x) (q x) (r x) (s x)).2.2.1)
    simp only [mass_add] at h
    simpa only [atom,card_mass,pattern] using h
  · have h := mass_congr xs _ _ (fun x => (cut_table (p x) (q x) (r x) (s x)).2.2.2.1)
    simp only [mass_add] at h
    simpa only [atom,card_mass,pattern] using h
  · have h := mass_congr xs _ _ (fun x => (cut_table (p x) (q x) (r x) (s x)).2.2.2.2.1)
    simp only [mass_add] at h
    simpa only [atom,card_mass,pattern] using h
  · have h := mass_congr xs _ _ (fun x => (cut_table (p x) (q x) (r x) (s x)).2.2.2.2.2.1)
    simp only [mass_add] at h
    simpa only [atom,card_mass,pattern] using h
  · have h := mass_congr xs _ _ (fun x => (cut_table (p x) (q x) (r x) (s x)).2.2.2.2.2.2)
    simp only [mass_add] at h
    simpa only [atom,card_mass,pattern] using h

/-- At most two repeated memberships cannot connect all four sets.
    This is integer arithmetic, independent of any bounded universe. -/
theorem budget_cuts (ab ac bc ad bd cd abc abd acd bcd abcd : Nat)
    (budget : ab+ac+bc+ad+bd+cd + 2*(abc+abd+acd+bcd)+3*abcd ≤ 2) :
    ab+ac+ad+abc+abd+acd+abcd=0 ∨
    ab+bc+bd+abc+abd+bcd+abcd=0 ∨
    ac+bc+cd+abc+acd+bcd+abcd=0 ∨
    ad+bd+cd+abd+acd+bcd+abcd=0 ∨
    ac+bc+ad+bd+abc+abd+acd+bcd+abcd=0 ∨
    ab+bc+ad+cd+abc+abd+acd+bcd+abcd=0 ∨
    ab+ac+bd+cd+abc+abd+acd+bcd+abcd=0 := by
  by_cases ca : ab+ac+ad+abc+abd+acd+abcd=0
  · exact Or.inl ca
  right
  by_cases cb : ab+bc+bd+abc+abd+bcd+abcd=0
  · exact Or.inl cb
  right
  by_cases cc : ac+bc+cd+abc+acd+bcd+abcd=0
  · exact Or.inl cc
  right
  by_cases cd0 : ad+bd+cd+abd+acd+bcd+abcd=0
  · exact Or.inl cd0
  right
  have zero : abc=0 ∧ abd=0 ∧ acd=0 ∧ bcd=0 ∧ abcd=0 := by omega
  by_cases hab : ab=0
  · by_cases hac : ac=0
    · right; right; omega
    · right; left; omega
  · left; omega

/-- Four supports of size at most two and union at least six have a
    nontrivial disjoint split. Repetitions in the universe list are allowed. -/
theorem disconnected {A : Type} (xs : List A) (p q r s : A → Bool)
    (hp : card xs p≤2) (hq : card xs q≤2) (hr : card xs r≤2) (hs : card xs s≤2)
    (large : 6≤card xs (fun x => p x || q x || r x || s x)) :
    card xs (fun x => p x && (q x || r x || s x))=0 ∨
    card xs (fun x => q x && (p x || r x || s x))=0 ∨
    card xs (fun x => r x && (p x || q x || s x))=0 ∨
    card xs (fun x => s x && (p x || q x || r x))=0 ∨
    card xs (fun x => (p x || q x) && (r x || s x))=0 ∨
    card xs (fun x => (p x || r x) && (q x || s x))=0 ∨
    card xs (fun x => (p x || s x) && (q x || r x))=0 := by
  let v := atom xs p q r s
  have counted := membership_budget xs p q r s
  change card xs p+card xs q+card xs r+card xs s =
    card xs (fun x => p x || q x || r x || s x) +
      (v 3+v 5+v 6+v 9+v 10+v 12)+2*(v 7+v 11+v 13+v 14)+3*v 15 at counted
  have budget : v 3+v 5+v 6+v 9+v 10+v 12+2*(v 7+v 11+v 13+v 14)+3*v 15≤2 := by omega
  have cut := budget_cuts (v 3) (v 5) (v 6) (v 9) (v 10) (v 12) (v 7) (v 11) (v 13) (v 14) (v 15) budget
  have expanded := cut_expansions xs p q r s
  change card xs (fun x => p x && (q x || r x || s x)) = v 3+v 5+v 9+v 7+v 11+v 13+v 15 ∧
    card xs (fun x => q x && (p x || r x || s x)) = v 3+v 6+v 10+v 7+v 11+v 14+v 15 ∧
    card xs (fun x => r x && (p x || q x || s x)) = v 5+v 6+v 12+v 7+v 13+v 14+v 15 ∧
    card xs (fun x => s x && (p x || q x || r x)) = v 9+v 10+v 12+v 11+v 13+v 14+v 15 ∧
    card xs (fun x => (p x || q x) && (r x || s x)) = v 5+v 6+v 9+v 10+v 7+v 11+v 13+v 14+v 15 ∧
    card xs (fun x => (p x || r x) && (q x || s x)) = v 3+v 6+v 9+v 12+v 7+v 11+v 13+v 14+v 15 ∧
    card xs (fun x => (p x || s x) && (q x || r x)) = v 3+v 5+v 10+v 12+v 7+v 11+v 13+v 14+v 15 at expanded
  rcases cut with h | h | h | h | h | h | h
  · exact Or.inl (expanded.1.trans h)
  · exact Or.inr (Or.inl (expanded.2.1.trans h))
  · exact Or.inr (Or.inr (Or.inl (expanded.2.2.1.trans h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (expanded.2.2.2.1.trans h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (expanded.2.2.2.2.1.trans (by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (expanded.2.2.2.2.2.1.trans h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (expanded.2.2.2.2.2.2.trans h))))))

end NPFormal.FourSetCuts
