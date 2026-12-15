import NPFormal.Numeric.ArithmeticScale
import NPFormal.Numeric.NumericRoutes

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasScale
open PartitionCore ArithmeticScale

variable {n : Nat}

/-- The bound participates in the same scaling as the coefficients.
    Partition uses a zero placeholder and has no bound field. -/
structure Row (n : Nat) where
  a : Fin n → Nat
  b : Nat

def content (r : Row n) := (List.ofFn r.a).foldr Nat.gcd r.b
def divisor (r : Row n) := if content r = 0 then 1 else content r
def reduce (r : Row n) : Row n := ⟨fun i => r.a i / divisor r, r.b / divisor r⟩
def times (k : Nat) (r : Row n) : Row n := ⟨scaled r.a k, k*r.b⟩

theorem positive (r : Row n) : 0 < divisor r := by unfold divisor; split <;> omega

theorem common (r : Row n) (k : Nat) :
    k ∣ content r ↔ k ∣ r.b ∧ ∀ i, k ∣ r.a i := by
  have aux (l : List Nat) : k ∣ l.foldr Nat.gcd r.b ↔ k ∣ r.b ∧ ∀ x ∈ l, k ∣ x := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.foldr_cons,Nat.dvd_gcd_iff,ih,List.forall_mem_cons]
      exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  rw [content,aux]
  simp [List.mem_ofFn]

theorem ext {r s : Row n} (a : r.a = s.a) (b : r.b = s.b) : r = s := by
  cases r
  cases s
  simp_all

theorem recover (r : Row n) : times (divisor r) (reduce r) = r := by
  have h : divisor r ∣ content r := by unfold divisor; split <;> simp
  obtain ⟨hb,ha⟩ := (common r _).mp h
  exact ext (funext fun i => Nat.mul_div_cancel' (ha i)) (Nat.mul_div_cancel' hb)

theorem hom (r : Row n) (k : Nat) : content (times k r) = k * content r := by
  have aux (xs : List Nat) :
      (xs.map (fun x => k*x)).foldr Nat.gcd (k*r.b) = k * xs.foldr Nat.gcd r.b := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.foldr_cons,ih,Nat.gcd_mul_left]
  have eq : List.ofFn (times k r).a = (List.ofFn r.a).map (fun x => k*x) := by
    rw [List.map_ofFn]
    rfl
  rw [content,eq]
  exact aux _

theorem primitive (r : Row n) (h : content r ≠ 0) : content (reduce r) = 1 := by
  have eq := hom (reduce r) (divisor r)
  rw [recover] at eq
  apply Nat.eq_of_mul_eq_mul_left (positive r)
  rw [← eq,Nat.mul_one,divisor,ite_eq_right h]

/-- Equality after multiplying either side by positive integers includes
    every rational rescaling that keeps all entries integral. -/
def SameRay (r s : Row n) := ∃ k l : Nat, 0 < k ∧ 0 < l ∧ times k r = times l s

theorem attains (r : Row n) : SameRay r (reduce r) :=
  ⟨1,divisor r,by decide,positive r,by rw [recover]; exact ext (funext fun i => Nat.one_mul _) (Nat.one_mul _)⟩

theorem multiples (r s : Row n) (ok : SameRay r s) : times (divisor s) (reduce r) = s := by
  obtain ⟨k,l,pk,pl,eq⟩ := ok
  have same := congrArg content eq
  rw [hom,hom] at same
  have dr := (common r (divisor r)).mp (by unfold divisor; split <;> simp)
  have cancel (x y : Nat) (d : divisor r ∣ x) (dz : content r = 0 → x = 0) (h : k*x = l*y) : divisor s * (x / divisor r) = y := by
    by_cases zero : content r = 0
    · rw [dz zero,Nat.mul_zero] at h
      have hy : y = 0 := (Nat.mul_eq_zero.mp h.symm).resolve_left (Nat.ne_of_gt pl)
      simp [dz zero,hy]
    · have nz : content s ≠ 0 := by
        intro zs
        rw [zs,Nat.mul_zero] at same
        exact zero ((Nat.mul_eq_zero.mp same).resolve_left (Nat.ne_of_gt pk))
      have sameD : k * divisor r = l * divisor s := by
        simpa only [divisor,ite_eq_right zero,ite_eq_right nz] using same
      apply Nat.eq_of_mul_eq_mul_left pl
      rw [← Nat.mul_assoc,← sameD,Nat.mul_assoc,← h]
      rw [Nat.mul_div_cancel' d]
  have z (h : content r = 0) := (common r 0).mp (by simp [h])
  exact ext (funext fun i => cancel _ _ (dr.2 i) (fun h => by simpa using (z h).2 i)
    (congrArg (fun t => t.a i) eq)) (cancel _ _ dr.1 (fun h => by simpa using (z h).1) (congrArg Row.b eq))

def bits (r : Row n) := UnsignedFields.field (List.ofFn r.a)

theorem fit (r : Row n) (i : Fin n) : r.a i < 2 ^ bits r :=
  UnsignedFields.fits _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem minimum (r s : Row n) (ok : SameRay r s) (ba bb : Nat) (pa : 0 < ba) (pb : 0 < bb)
    (ha : ∀ i, s.a i < 2^ba) (hb : s.b < 2^bb) :
    bits (reduce r) ≤ ba ∧ BinaryWidths.width (reduce r).b ≤ bb := by
  have eq := multiples r s ok
  have lower (x : Nat) : x ≤ divisor s * x := by
    simpa using Nat.mul_le_mul_right x (positive s)
  constructor
  · apply UnsignedFields.minimum _ _ pa
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    apply Nat.lt_of_le_of_lt (lower _)
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (fun t => t.a i) eq)) (ha i)
  · apply BinaryWidths.minimum _ _ pb
    apply Nat.lt_of_le_of_lt (lower _)
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg Row.b eq)) hb

theorem weight_eq (r : Row n) (w : Fin n → Bool) :
    divisor r * weight (reduce r).a w = weight r.a w := by
  rw [← weight_scaled]
  exact congrArg (fun t => weight t.a w) (recover r)

theorem bound_eq (r : Row n) : divisor r * (reduce r).b = r.b := congrArg Row.b (recover r)

end NPFormal.AtlasScale
