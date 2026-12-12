import RankedFifteenColor
import ForestColorCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RankedFifteenColorMinimum
open ThreeColorWords ThreeColorExtension ForestColorCounts
open RankedFifteenBounds (amount positive)

theorem odd_retained {g : Graph} (forest : Forest g) (b : Nat) (divides : 5*2^b∣count g) :
    5*2^b∣rootedCount forest := by
  have cop : Nat.Coprime (5*2^b) 3 :=
    (by decide : Nat.Coprime 5 3).mul_left ((by decide : Nat.Coprime 2 3).pow_left b)
  rw [count_factor forest] at divides
  exact (cop.pow_right (rootCount forest)).dvd_of_dvd_mul_left divides

theorem count_positive {g : Graph} (forest : Forest g) (live : 0<count g) : 0<rootedCount forest := by
  rw [count_factor forest] at live
  exact Nat.pos_of_ne_zero (fun h => by simp [h] at live)

theorem capacity {g : Graph} (forest : Forest g) (b : Nat)
    (live : 0<count g) (divides : 5*2^b∣count g) :
    b+3≤childCount forest ∧ childCount forest<(edges g).length := by
  have dvd := odd_retained forest b divides
  have low := Nat.le_of_dvd (count_positive forest live) dvd
  have cap := bit_capacity forest
  constructor
  · apply Nat.le_of_not_gt
    intro few
    have pow := Nat.pow_le_pow_right (by decide : 1≤(2 : Nat)) (show childCount forest≤b+2 by omega)
    rw [Nat.pow_add] at pow
    have power := Nat.two_pow_pos b
    omega
  · have le := edge_lower forest
    apply Nat.lt_of_le_of_ne le
    intro eq
    have power := forest_count forest eq.symm
    have dv : 5∣rootedCount forest := Nat.dvd_trans (Nat.dvd_mul_right 5 (2^b)) dvd
    rw [power] at dv
    obtain ⟨k,same⟩ := dv
    exact (by decide : (5 : Nat)≠1) (ILPCountBounds.odd_factor_power 5 k _ (by decide) same.symm)

theorem raw_divides (b q : Nat) : 5*2^b∣amount b*q := by
  refine ⟨3*q,?_⟩
  unfold amount
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,show 3*5=15 by decide,show 5*3=15 by decide]

theorem raw_minima (g : Graph) (b q : Nat) (positiveQ : 0<q) (models : count g=amount b*q) :
    b+4≤g.n ∧ b+4≤(edges g).length := by
  let forest := discover g
  have evidence := capacity forest b (models.symm ▸ Nat.mul_pos (positive b) positiveQ)
    (models.symm ▸ raw_divides b q)
  have order := partition forest
  have root := roots_positive forest (by omega)
  omega

theorem strict_vertices (g : Graph) (b q : Nat) (strict : 1<q) (models : count g=amount b*q) :
    b+5≤g.n := by
  let forest := discover g
  have qpos : 0<q := by omega
  have evidence := capacity forest b (models.symm ▸ Nat.mul_pos (positive b) qpos)
    (models.symm ▸ raw_divides b q)
  have order := partition forest
  have root := roots_positive forest (by omega)
  have cap := bit_capacity forest
  apply Nat.le_of_not_gt
  intro few
  have one : rootCount forest=1 := by omega
  have size : childCount forest=b+3 := by omega
  have factors := count_factor forest
  rw [one,models] at factors
  rw [size,Nat.pow_add] at cap
  have double := Nat.mul_le_mul_left (amount b) (show 2≤q by omega)
  unfold amount at factors double
  have power := Nat.two_pow_pos b
  omega

theorem boundary_data (g : Graph) (q : Nat) (positiveQ : 0<q) (models : count g=15*q) :
    let forest := discover g
    10∣rootedCount forest := by
  let forest := discover g
  have same : count g=amount 0*q := models
  have live := same.symm ▸ Nat.mul_pos (positive 0) positiveQ
  have dvd := raw_divides 0 q
  rw [← same] at dvd
  have lower := (capacity forest 0 live dvd).2
  have nonempty : (edges g)≠[] := by
    intro empty
    change childCount forest<(edges g).length at lower
    rw [empty,List.length_nil] at lower
    omega
  rcases List.exists_mem_of_ne_nil _ nonempty with ⟨⟨u,v⟩,member⟩
  obtain ⟨lt,edge⟩ := (mem_edges g u v).mp member
  have different : u≠v := fun h => by subst v; exact Nat.lt_irrefl _ lt
  have even := even_count forest u v different edge
  have five : 5∣rootedCount forest := odd_retained forest 0 dvd
  obtain ⟨k,eqk⟩ := even
  rw [eqk] at five
  obtain ⟨l,eql⟩ := (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left five
  exact ⟨l,by rw [eqk,eql,← Nat.mul_assoc]⟩

theorem exact_impossible (g : Graph) : count g≠15 := by
  intro models
  let forest := discover g
  have live : 0<count g := by rw [models]; decide
  have dv := boundary_data g 1 (by decide) (by simpa using models)
  have minimum := Nat.le_of_dvd (count_positive forest live) dv
  have factors := count_factor forest
  obtain ⟨r,same⟩ := dv
  change rootedCount forest=10*r at same
  rw [models,same,← Nat.mul_assoc,Nat.mul_comm (3^(rootCount forest)) 10,Nat.mul_assoc] at factors
  omega

theorem boundary_edges (g : Graph) (q : Nat) (positiveQ : 0<q) (models : count g=15*q) :
    5≤(edges g).length := by
  let forest := discover g
  have same : count g=amount 0*q := models
  have live := same.symm ▸ Nat.mul_pos (positive 0) positiveQ
  have lower := (capacity forest 0 live (same.symm ▸ raw_divides 0 q)).2
  have cap := bit_capacity forest
  have minimum := Nat.le_of_dvd (count_positive forest live) (boundary_data g q positiveQ models)
  by_cases small : childCount forest≤3
  · have pow := Nat.pow_le_pow_right (by decide : 1≤(2 : Nat)) small
    omega
  · omega

theorem exact_minimum (g : Graph) (b : Nat) (same : count g=amount b) :
    b+4≤g.n ∧ b+4≤(edges g).length :=
  raw_minima g b 1 (by decide) (by simpa using same)

theorem strict_minimum (g : Graph) (b q : Nat) (strict : 1<q) (same : count g=amount b*q) :
    b+5≤g.n ∧ (if b=0 then 5 else b+4)≤(edges g).length := by
  refine ⟨strict_vertices g b q strict same,?_⟩
  by_cases zero : b=0
  · subst b
    exact boundary_edges g q (by omega) same
  · rw [ite_eq_right zero]
    exact (raw_minima g b q (by omega) same).2

theorem factor_three_at_joint_minimum (g : Graph) (b q : Nat) (strict : 1<q)
    (same : count g=amount b*q) (vertices : g.n=b+5) (m : (edges g).length=b+4) : q=3 := by
  let forest := discover g
  have live : 0<count g := same.symm ▸ Nat.mul_pos (positive b) (by omega)
  have dvd : 5*2^b∣count g := same.symm ▸ raw_divides b q
  have bounds := capacity forest b live dvd
  have order := partition forest
  have k : childCount forest=b+3 := by omega
  have c : rootCount forest=2 := by omega
  have cap := bit_capacity forest
  rw [k,Nat.pow_add] at cap
  obtain ⟨d,h⟩ := odd_retained forest b dvd
  have positiveD : 0<d := by
    have nonzero := count_positive forest live
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at h
    omega
  have one : d=1 := by
    by_cases large : 2≤d
    · have low := Nat.mul_le_mul_left (5*2^b) large
      rw [← h] at low
      have power := Nat.two_pow_pos b
      omega
    · omega
  apply Nat.eq_of_mul_eq_mul_left (positive b)
  calc
    amount b*q = count g := same.symm
    _ = 3^(rootCount forest)*rootedCount forest := count_factor forest
    _ = amount b*3 := by rw [c,h,one]; unfold amount; omega

theorem count_of_rank (g : Graph) (q : Nat) (e : WitnessEquiv (Fin q) (Models g)) : count g=q := by
  have same := witness_count_eq e.symm (modelEnumeration g) (finEnumeration q)
  simpa only [modelEnumeration,Enumeration.map,List.length_map,finEnumeration,List.length_finRange,count] using same

theorem exact_count (b : Nat) (live : 0<b) : count (RankedFifteenColor.exactGraph b)=amount b :=
  count_of_rank _ _ ((RankedFifteenColor.exactCode b live).trans (labeled _))

theorem strict_count (b : Nat) :
    count (RankedFifteenColor.strictGraph b)=amount b*RankedFifteenColor.factor b :=
  count_of_rank _ _ (((WitnessEquiv.finProduct _ _ (by have := RankedFifteenColor.factor_strict b; omega)).symm.trans
    (RankedFifteenColor.strictCode b)).trans (labeled _))

theorem sixfold (b q : Nat) : 6*amount b*q=amount (b+1)*(3*q) := by
  rw [RankedFifteenFrontier.next_amount]
  rw [show 6=2*3 by decide]
  ac_rfl

/-- This bound uses only the labeled cardinality. A normalized target with
    a six-element palette orbit at each solution satisfies the hypothesis. -/
theorem factor_six_minima (g : Graph) (b q : Nat) (live : 0<q) (models : count g=6*amount b*q) :
    b+6≤g.n ∧ b+5≤(edges g).length := by
  rw [sixfold] at models
  exact ⟨strict_vertices g (b+1) (3*q) (by omega) models,
    (raw_minima g (b+1) (3*q) (by omega) models).2⟩

theorem factor_six_strict_vertices (g : Graph) (b q : Nat) (strict : 1<q)
    (models : count g=6*amount b*q) : b+7≤g.n := by
  let forest := discover g
  have normalized := models.trans (sixfold b q)
  have live : 0<count g := normalized.symm ▸ Nat.mul_pos (positive (b+1)) (by omega)
  have dvd := normalized.symm ▸ raw_divides (b+1) (3*q)
  have bounds := capacity forest (b+1) live dvd
  have size := partition forest
  have root := roots_positive forest (by omega)
  have factorEq := count_factor forest
  have low := Nat.mul_le_mul_left (6*amount b) (show 2≤q by omega)
  unfold amount at low models
  rw [models] at factorEq
  have power := Nat.two_pow_pos b
  apply Nat.le_of_not_gt
  intro few
  have cap := bit_capacity forest
  by_cases one : rootCount forest=1
  · have pow := Nat.pow_le_pow_right (by decide : 1≤(2 : Nat)) (show childCount forest≤b+5 by omega)
    rw [one,Nat.pow_one] at factorEq
    rw [Nat.pow_add] at pow
    omega
  · have two : rootCount forest=2 := by omega
    have pow := Nat.pow_le_pow_right (by decide : 1≤(2 : Nat)) (show childCount forest≤b+4 by omega)
    rw [two] at factorEq
    rw [Nat.pow_add] at pow
    omega

end NPFormal.RankedFifteenColorMinimum
