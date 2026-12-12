import RankedFifteenColorMinimum
import ThreeColorOrbits
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RankedFifteenNormalizedMinimum
open ThreeColorWords ThreeColorExtension ThreeColorOrbits
open RankedFifteenBounds (amount)
open RankedFifteenColorMinimum (factor_six_minima factor_six_strict_vertices)

theorem labeled_count (g : Graph) (b q : Nat) (models : normalizedCount g=amount b*q) :
    count g=6*amount b*q := by
  classical
  by_cases found : ∃ u v : Fin g.n, u.val<v.val ∧ g.adjacent u v=true
  · obtain ⟨u,v,lt,edge⟩ := found
    have ne : u≠v := fun eq => by subst v; exact Nat.lt_irrefl _ lt
    rw [count_with_edge g u v ne edge,models,Nat.mul_assoc]
  · have empty : Edgeless g := fun u v lt => Bool.eq_false_iff.mpr (fun h => found ⟨u,v,lt,h⟩)
    have divides : 3∣normalizedCount g := by
      rw [models]
      exact ⟨5*2^b*q,by unfold amount; simp only [← Nat.mul_assoc]⟩
    exact (edgeless_not_divisible g empty divides).elim

theorem exact_minimum (g : Graph) (b : Nat) (models : normalizedCount g=amount b) :
    b+6≤g.n ∧ b+5≤(edges g).length :=
  factor_six_minima g b 1 (by decide) (labeled_count g b 1 (by simpa using models))

theorem strict_minimum (g : Graph) (b q : Nat) (strict : 1<q)
    (models : normalizedCount g=amount b*q) : b+7≤g.n ∧ b+5≤(edges g).length :=
  ⟨factor_six_strict_vertices g b q strict (labeled_count g b q models),
    (factor_six_minima g b q (by omega) (labeled_count g b q models)).2⟩

theorem count_of_rank (g : Graph) (q : Nat) (rank : WitnessEquiv (Fin q) (Normalized g)) :
    normalizedCount g=q := by
  simpa only [normalizedCount,finEnumeration,List.length_finRange] using
    witness_count_eq rank.symm (normalizedEnumeration g) (finEnumeration q)

theorem exact_count (b : Nat) :
    normalizedCount (RankedFifteenColor.normGraph b)=amount b :=
  count_of_rank _ _ (RankedFifteenColor.normCode b)

theorem strict_count (b : Nat) :
    normalizedCount (append (RankedFifteenColor.normGraph b) none)=amount b*3 :=
  count_of_rank _ _ ((WitnessEquiv.finProduct _ _ (by decide)).symm.trans (RankedFifteenColor.normStrictCode b))

end NPFormal.RankedFifteenNormalizedMinimum
