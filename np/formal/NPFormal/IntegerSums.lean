import Std
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true
namespace NPFormal.IntegerSums

def total {A : Type} (xs : List A) (f : A → Int) : Int := (xs.map f).sum

theorem total_congr {A : Type} (xs : List A) (f g : A → Int) (same : ∀ x∈xs, f x=g x) :
    total xs f=total xs g := congrArg List.sum (List.map_congr_left same)

theorem total_add {A : Type} (xs : List A) (f g : A → Int) :
    total xs (fun x => f x+g x)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [total] at *; omega

theorem total_zero {A : Type} (xs : List A) (f : A → Int) (zero : ∀ x∈xs, f x=0) : total xs f=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have head := zero a (by simp)
    have tail := ih (fun x member => zero x (by simp [member]))
    change f a+total xs f=0
    rw [head,tail]; rfl

def delta {A : Type} [DecidableEq A] (i : A) (a : Int) : A → Int := fun j => if j=i then a else 0

theorem total_point {A : Type} [DecidableEq A] (xs : List A) (unique : xs.Nodup)
    (i : A) (member : i∈xs) (a : Int) : total xs (delta i a)=a := by
  induction xs with
  | nil => simp at member
  | cons x xs ih =>
    have fresh := (List.nodup_cons.mp unique).1
    have rest := (List.nodup_cons.mp unique).2
    by_cases same : x=i
    · subst i
      have tail : total xs (delta x a)=0 := total_zero xs _ (by
        intro j later
        by_cases equal : j=x
        · exact False.elim (fresh (equal ▸ later))
        · exact ite_eq_right equal)
      change delta x a x+total xs (delta x a)=a
      rw [show delta x a x=a by simp [delta],tail]
      omega
    · have later : i∈xs := by
        rcases List.mem_cons.mp member with equal | later
        · exact False.elim (same equal.symm)
        · exact later
      change (if x=i then a else 0)+total xs (delta i a)=a
      rw [ite_eq_right same,ih rest later]
      omega

def bit (b : Bool) : Int := if b then 1 else 0
def dot {A : Type} (xs : List A) (f : A → Int) (w : A → Bool) := total xs (fun i => f i*bit (w i))

theorem dot_point {A : Type} [DecidableEq A] (xs : List A) (unique : xs.Nodup)
    (i : A) (member : i∈xs) (a : Int) (w : A → Bool) :
    dot xs (delta i a) w=a*bit (w i) := by
  have summands : ∀ j∈xs, delta i a j*bit (w j)=delta i (a*bit (w i)) j := by
    intro j _
    by_cases same : j=i
    · subst j; simp [delta]
    · simp [delta,same]
  exact (total_congr xs _ _ summands).trans (total_point xs unique i member (a*bit (w i)))

theorem dot_add {A : Type} (xs : List A) (f g : A → Int) (w : A → Bool) :
    dot xs (fun i => f i+g i) w=dot xs f w+dot xs g w := by
  simp only [dot,Int.add_mul]
  exact total_add xs _ _

theorem bit_count {A : Type} (xs : List A) (w : A → Bool) :
    total xs (fun i => bit (w i))=((xs.filter w).length : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases value : w a <;> simp [total,bit,value] at * <;> omega

theorem total_scale {A : Type} (xs : List A) (a : Int) (f : A → Int) :
    total xs (fun i => a*f i)=a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change a*f x+total xs (fun i => a*f i)=a*(f x+total xs f)
    rw [ih,Int.mul_add]

theorem dot_constant {A : Type} (xs : List A) (a : Int) (w : A → Bool) :
    dot xs (fun _ => a) w=a*((xs.filter w).length : Int) :=
  (total_scale xs a (fun i => bit (w i))).trans (congrArg (fun z => a*z) (bit_count xs w))

def pairCoeff {A : Type} [DecidableEq A] (u v : A) (a : Int) : A → Int :=
  fun i => if i=u ∨ i=v then a else 0

theorem pair_split {A : Type} [DecidableEq A] (u v : A) (distinct : u≠v) (a : Int) :
    pairCoeff u v a=(fun i => delta u a i+delta v a i) := by
  funext i
  by_cases first : i=u
  · subst i
    simp [pairCoeff,delta,distinct]
  · by_cases last : i=v
    · subst i
      simp [pairCoeff,delta,first]
    · simp [pairCoeff,delta,first,last]

theorem dot_pair {A : Type} [DecidableEq A] (xs : List A) (unique : xs.Nodup)
    (u v : A) (distinct : u≠v) (first : u∈xs) (last : v∈xs) (a : Int) (w : A → Bool) :
    dot xs (pairCoeff u v a) w=a*bit (w u)+a*bit (w v) := by
  rw [pair_split u v distinct a,dot_add,dot_point xs unique u first,dot_point xs unique v last]

theorem pair_support {A : Type} [DecidableEq A] (xs : List A) (unique : xs.Nodup)
    (u v : A) (distinct : u≠v) (first : u∈xs) (last : v∈xs) (a : Int) (nonzero : a≠0) :
    (xs.filter (fun i => decide (pairCoeff u v a i≠0))).length=2 := by
  have summands : ∀ i∈xs, bit (decide (pairCoeff u v a i≠0))=pairCoeff u v 1 i*bit true := by
    intro i _
    by_cases selected : i=u ∨ i=v <;> simp [pairCoeff,bit,selected,nonzero]
  have reduced := total_congr xs _ _ summands
  have value := dot_pair xs unique u v distinct first last 1 (fun _ => true)
  have totalTwo : total xs (fun i => bit (decide (pairCoeff u v a i≠0)))=2 := by
    change _=2
    have equal := reduced.trans value
    simpa [bit] using equal
  have count := bit_count xs (fun i => decide (pairCoeff u v a i≠0))
  omega

theorem independent_row (x y : Bool) :
    bit x+bit y≤1 ↔ ¬(x=true ∧ y=true) := by
  cases x <;> cases y <;> decide

theorem cover_row (x y : Bool) :
    (-1)*bit x+(-1)*bit y≤ -1 ↔ x=true ∨ y=true := by
  cases x <;> cases y <;> decide

end NPFormal.IntegerSums
