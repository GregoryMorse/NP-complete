import NPFormal.Hamiltonian.PathCycleSemantics

namespace NPFormal.UndirectedPathEndpoints

open PermutationMatrix
open PathCycleSemantics (steps direction head tail)

theorem degree_one_endpoint {n : Nat} (positive : 0 < n) (adj : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adj u v = adj v u) (p : Permutation n)
    (walk : steps adj p) (vertex neighbor : Fin n)
    (only : ∀ u, adj vertex u = true → u = neighbor) :
    p.val (head n positive) = vertex ∨ p.val (tail n positive) = vertex := by
  obtain ⟨index, location⟩ := p.property.2 vertex
  by_cases first : index.val = 0
  · exact Or.inl ((congrArg p.val (Fin.ext first : index = head n positive)).symm.trans location)
  · by_cases final : index.val+1 = n
    · have lastPos : index = tail n positive := Fin.ext (by change index.val=n-1; omega)
      exact Or.inr ((congrArg p.val lastPos).symm.trans location)
    · have bound := index.isLt
      let before : Fin n := ⟨index.val-1, by omega⟩
      let after : Fin n := ⟨index.val+1, by omega⟩
      have enters := walk before index (by change index.val=index.val-1+1; omega)
      have leaves := walk index after rfl
      have left : p.val before = neighbor := only _ (by rw [← location, symmetric]; exact enters)
      have right : p.val after = neighbor := only _ (by rwa [← location])
      have same := p.property.1 _ _ (left.trans right.symm)
      have labels := congrArg Fin.val same
      change index.val-1=index.val+1 at labels
      omega

theorem ordered_endpoints {n : Nat} (large : 2 ≤ n) (adj : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adj u v = adj v u) (p : Permutation n)
    (walk : steps adj p) (oriented : direction false p)
    (u v left right : Fin n) (order : u.val < v.val)
    (onlyU : ∀ w, adj u w = true → w = left)
    (onlyV : ∀ w, adj v w = true → w = right) :
    p.val (head n (by omega)) = u ∧ p.val (tail n (by omega)) = v := by
  have positive : 0 < n := by omega
  have uEnd := degree_one_endpoint positive adj symmetric p walk u left onlyU
  have vEnd := degree_one_endpoint positive adj symmetric p walk v right onlyV
  have distinct := Nat.ne_of_lt order
  rcases uEnd with uFirst | uLast <;> rcases vEnd with vFirst | vLast
  · exact (distinct (congrArg Fin.val (uFirst.symm.trans vFirst))).elim
  · exact ⟨uFirst,vLast⟩
  · have ascending := oriented rfl (head n positive) (tail n positive) rfl
      (by change n-1+1=n; omega) large
    rw [vFirst,uLast] at ascending
    omega
  · exact (distinct (congrArg Fin.val (uLast.symm.trans vLast))).elim

end NPFormal.UndirectedPathEndpoints
