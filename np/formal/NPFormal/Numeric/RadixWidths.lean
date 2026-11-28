import NPFormal.BinaryWidths
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RadixWidths
open BinaryWidths

/-- The normalized-fill comparison uses integer cross multiplication. Its
    direction is decreasing from the least significant digit. -/
theorem exchange (b c d e : Nat) (hb : 0<b) (hc : 0<c) :
    d+b*e≤e+c*d ↔ (b-1)*e≤(c-1)*d := by
  have left : b*e=e+(b-1)*e := calc
    b*e = (1+(b-1))*e := congrArg (fun x => x*e) (by omega)
    _ = e+(b-1)*e := by rw [Nat.add_mul,Nat.one_mul]
  have right : c*d=d+(c-1)*d := calc
    c*d = (1+(c-1))*d := congrArg (fun x => x*d) (by omega)
    _ = d+(c-1)*d := by rw [Nat.add_mul,Nat.one_mul]
  rw [left,right]
  omega

theorem exchange_with_tail (b c d e t : Nat) (hb : 0<b) (hc : 0<c)
    (order : (b-1)*e≤(c-1)*d) :
    d+b*(e+c*t)≤e+c*(d+b*t) := by
  have base := (exchange b c d e hb hc).mpr order
  have tail : b*(c*t)=c*(b*t) := by ac_rfl
  rw [Nat.mul_add,Nat.mul_add,← Nat.add_assoc,← Nat.add_assoc,tail]
  exact Nat.add_le_add_right base _

theorem monotone {x y : Nat} (order : x≤y) : width x≤width y :=
  minimum x (width y) (positive y) (Nat.lt_of_le_of_lt order (fits y))

theorem interval {v x : Nat} (lower : v≤x) (upper : x<2*v) :
    width v≤width x ∧ width x≤width v+1 := by
  have base := fits v
  have capacity : x<2^(width v+1) := by
    rw [Nat.pow_succ]
    omega
  exact ⟨monotone lower,minimum x _ (by omega) capacity⟩

/-- Both dimensions have a common optimum whenever the maximum item and
    target lie in the same interval of multiplicative span less than two. -/
theorem shared_minimum {A : Type} (v : Nat) (item target : A → Nat)
    (lower : ∀ a,v≤item a) (paired : ∀ a,item a≤target a) (upper : ∀ a,target a<2*v)
    (anyItemMin anyTargetMin : A)
    (bestItem : ∀ a,width (item anyItemMin)≤width (item a))
    (bestTarget : ∀ a,width (target anyTargetMin)≤width (target a)) :
    ∃ chosen, (∀ a,width (item chosen)≤width (item a)) ∧
      (∀ a,width (target chosen)≤width (target a)) := by
  by_cases small : width (target anyTargetMin)=width v
  · refine ⟨anyTargetMin,?_,bestTarget⟩
    intro a
    have chosen := monotone (paired anyTargetMin)
    have lower' := monotone (lower a)
    omega
  · refine ⟨anyItemMin,bestItem,?_⟩
    intro a
    have bounded (x : A) := interval (Nat.le_trans (lower x) (paired x)) (upper x)
    have minBound := bounded anyTargetMin
    have itemBound := bounded anyItemMin
    have otherBound := bounded a
    have ordering := bestTarget a
    omega

end NPFormal.RadixWidths
