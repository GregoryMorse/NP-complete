import NPFormal.Numeric.ZeroWeights
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ZeroSound
open PartitionCore ZeroLayout

def radius {n m : Nat} (p : Pattern n m) (target : Nat) : Nat := max target (mass (source p)-target)

def base {n m : Nat} (p : Pattern n m) (target : Nat) : Nat := radius p target+1

def goal {n m : Nat} (p : Pattern n m) (target : Nat) : Nat := target+tagMass p (base p target)

theorem residual_bound {n m : Nat} (p : Pattern n m) (target : Nat) (w : Fin n → Bool) :
    -(radius p target : Int)≤(weight (source p) w : Int)-(target : Int) ∧
      (weight (source p) w : Int)-(target : Int)≤(radius p target : Int) := by
  have selected := AnchorCore.selected_bound (source p) w
  have lower := Nat.le_max_left target (mass (source p)-target)
  have upper := Nat.le_max_right target (mass (source p)-target)
  unfold radius
  omega

theorem no_extra_models {n m : Nat} (p : Pattern n m) (target : Nat) (w : Fin m → Bool)
    (accepted : weight (expanded p (base p target)) w=goal p target) :
    weight (source p) (decode p w)=target ∧ ∀ term∈terms p (base p target) w,term.2=0 := by
  have identity := ZeroWeights.decomposition p (base p target) w
  rw [accepted] at identity
  change ((target+tagMass p (base p target) : Nat) : Int)=_ at identity
  simp only [Int.natCast_add] at identity
  have equation : (weight (source p) (decode p w) : Int)-(target : Int)+
      PartitionTags.signedSum (terms p (base p target) w)=0 := by omega
  have separated : PartitionTags.Separates (radius p target) ((terms p (base p target) w).map Prod.fst) := by
    rw [term_weights]
    exact PartitionTags.source_separates (radius p target) (zeros p)
  have result := PartitionTags.no_cancellation (radius p target) (terms p (base p target) w)
    ((weight (source p) (decode p w) : Int)-(target : Int)) separated (terms_range p _ w)
    (residual_bound p target (decode p w)) equation
  exact ⟨by omega,result.2⟩

def witnesses {n m : Nat} (p : Pattern n m) (target : Nat) :
    WitnessEquiv {w : Fin n → Bool // weight (source p) w=target}
      {w : Fin m → Bool // weight (expanded p (base p target)) w=goal p target} where
  encode w := ⟨encode p w.val,by rw [ZeroWeights.encode_weight,w.property];rfl⟩
  decode w := ⟨decode p w.val,(no_extra_models p target w.val w.property).1⟩
  decode_encode w := Subtype.ext (ZeroLayout.decode_encode p w.val)
  encode_decode w := Subtype.ext (reconstruct p (base p target) w.val (no_extra_models p target w.val w.property).2)

theorem base_positive {n m : Nat} (p : Pattern n m) (target : Nat) : 0<base p target := by
  unfold base
  omega

theorem goal_bound {n m : Nat} (p : Pattern n m) (target : Nat) :
    goal p target<base p target*2^(zeros p) := by
  have bound : target<base p target := by
    have lower := Nat.le_max_left target (mass (source p)-target)
    unfold base radius
    omega
  have balance := geometric_balance p (base p target)
  unfold goal
  omega

theorem tag_mass_formula {n m : Nat} (p : Pattern n m) (target : Nat) :
    tagMass p (base p target)=base p target*2^(zeros p)-base p target := by
  have balance := geometric_balance p (base p target)
  omega

theorem base_le_reference {n m : Nat} (p : Pattern n m) (target : Nat) (feasible : target≤mass (source p)) :
    base p target≤mass (source p)+1 := by
  unfold base radius
  omega

theorem false_weight {n : Nat} (a : Fin n → Nat) : weight a (fun _ => false)=0 := by
  have general (xs : List (Fin n)) : LinearPairs.naturalValue xs a (fun _ => false)=0 := by
    induction xs with
    | nil => rfl
    | cons i rest ih => simpa [LinearPairs.naturalValue] using ih
  exact general (List.finRange n)

theorem minimum_radius {n m : Nat} (p : Pattern n m) (target bound : Nat)
    (bounds : ∀ w : Fin n → Bool, -(bound : Int)≤(weight (source p) w : Int)-(target : Int) ∧
      (weight (source p) w : Int)-(target : Int)≤(bound : Int)) : radius p target≤bound := by
  have first := (bounds (fun _ => false)).1
  have last := (bounds (fun _ => true)).2
  rw [false_weight] at first
  rw [AnchorCore.all_selected] at last
  unfold radius
  omega

theorem tag_class_minimum {n m : Nat} (p : Pattern n m) (target : Nat) (tags : List Nat)
    (separated : PartitionTags.Separates (radius p target) tags) (k : Nat) (inside : k<tags.length) :
    base p target*2^k≤tags[k] := PartitionTags.minimum (radius p target) tags separated k inside

end NPFormal.ZeroSound
