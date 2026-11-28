import NPFormal.FiniteGraphCounts
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.FiniteEdgeCodes
open FiniteGraphCounts

def sorted {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) (u v : Fin n)
    (different : u≠v) (edge : adjacent u v=true) : Edge adjacent :=
  if less : u.val<v.val then ⟨(u,v),less,edge⟩ else
    ⟨(v,u),by
      change v.val<u.val
      have values : u.val≠v.val := fun same => different (Fin.ext same)
      omega,(symmetric _ _).trans edge⟩

theorem sorted_cases {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) (u v : Fin n)
    (different : u≠v) (edge : adjacent u v=true) :
    (sorted adjacent symmetric u v different edge).val=(u,v) ∨
      (sorted adjacent symmetric u v different edge).val=(v,u) := by
  by_cases less : u.val<v.val
  · exact Or.inl (by simp [sorted,less])
  · exact Or.inr (by simp [sorted,less])

theorem unique {n : Nat} (adjacent : Fin n → Fin n → Bool) (e f : Edge adjacent)
    (same : e.val=f.val ∨ e.val=(f.val.2,f.val.1)) : e=f := by
  rcases same with forward | backward
  · exact Subtype.ext forward
  · have left := e.property.1
    have right := f.property.1
    rw [backward] at left
    change f.val.2.val<f.val.1.val at left
    omega

theorem sorted_unique {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) (u v : Fin n)
    (different : u≠v) (edge : adjacent u v=true) (e : Edge adjacent)
    (ends : e.val=(u,v) ∨ e.val=(v,u)) : sorted adjacent symmetric u v different edge=e := by
  apply unique adjacent
  rcases sorted_cases adjacent symmetric u v different edge with forward | backward <;>
    rcases ends with first | second
  · exact Or.inl (forward.trans first.symm)
  · exact Or.inr (by rw [forward,second])
  · exact Or.inr (by rw [backward,first])
  · exact Or.inl (backward.trans second.symm)

def other {n : Nat} (adjacent : Fin n → Fin n → Bool) (u : Fin n) (e : Edge adjacent) : Fin n :=
  if e.val.1=u then e.val.2 else e.val.1

theorem other_sorted {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) (u v : Fin n)
    (different : u≠v) (edge : adjacent u v=true) :
    other adjacent u (sorted adjacent symmetric u v different edge)=v := by
  rcases sorted_cases adjacent symmetric u v different edge with forward | backward
  · simp only [other,forward,ite_true]
  · simp only [other,backward,ite_eq_right (Ne.symm different)]

theorem two_edges {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) (noLoops : ∀ u, adjacent u u=false)
    (u a b : Fin n) (different : a≠b) (first : adjacent u a=true) (second : adjacent u b=true) :
    2≤(edges adjacent).length := by
  have leftDifferent : u≠a := by intro same; rw [← same,noLoops] at first; contradiction
  have rightDifferent : u≠b := by intro same; rw [← same,noLoops] at second; contradiction
  let left := sorted adjacent symmetric u a leftDifferent first
  let right := sorted adjacent symmetric u b rightDifferent second
  have distinct : left≠right := by
    intro same
    have values := congrArg (other adjacent u) same
    exact different (by simpa only [left,right,other_sorted] using values)
  have small : ([left,right] : List (Edge adjacent)).Nodup := by simp [distinct]
  have bound := small.length_le_of_subset (l₂:=(edgeEnumeration adjacent).values) (by
    intro e member
    exact (edgeEnumeration adjacent).complete e)
  simpa only [List.length_cons,List.length_nil,edgeEnumeration_length] using bound

end NPFormal.FiniteEdgeCodes
