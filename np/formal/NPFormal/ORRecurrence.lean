import NPFormal.ORFamily
set_option linter.unusedSimpArgs false
namespace NPFormal.ORRecurrence

structure Parameters where
  arity : Nat
  variables : Nat
  clauses : Nat
  pins : Nat
  deriving Repr

def base : Parameters := ⟨1,0,0,0⟩
def evenStep (p : Parameters) : Parameters :=
  ⟨2*p.arity,p.variables+p.arity+1,p.clauses+p.arity,p.pins+1⟩
def oddStep (p : Parameters) : Parameters :=
  ⟨2*p.arity+1,p.variables+p.arity+3,p.clauses+p.arity+p.pins+2,1⟩

/-- Little-endian digits below an implicit leading one; every positive arity
    has such a finite representation. No search bound occurs in the theorem. -/
def build : List Bool → Parameters
  | [] => base
  | false::bs => evenStep (build bs)
  | true::bs => oddStep (build bs)

def value : List Bool → Nat
  | [] => 1
  | false::bs => 2*value bs
  | true::bs => 2*value bs+1

theorem arity (bs : List Bool) : (build bs).arity=value bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [build,value,evenStep,oddStep,ih]

theorem positive (bs : List Bool) : 0<value bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [value] <;> omega

/-- The exact size formula: N=k+depth+popcount(k)-2. -/
theorem variables_closed (bs : List Bool) :
    (build bs).variables+1=value bs+bs.length+bs.count true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have a:=arity bs
    cases b <;> simp [build,value,evenStep,oddStep,List.count_cons] <;> omega

/-- A forest has one less clause per component; pins name those components. -/
theorem forest_sizes (bs : List Bool) : (build bs).variables=(build bs).clauses+(build bs).pins := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [build,evenStep,oddStep] <;> omega

theorem pins_positive (bs : List Bool) (nonempty : bs ≠ []) : 0<(build bs).pins := by
  cases bs with
  | nil => exact False.elim (nonempty rfl)
  | cons b bs => cases b <;> simp [build,evenStep,oddStep]

/-- Uniform all-arity near-linear size bounds, with logarithmic bit depth. -/
theorem size_bound (bs : List Bool) :
    (build bs).variables+1≤ value bs+2*bs.length ∧
    (build bs).clauses≤ (build bs).variables := by
  have exactSize:=variables_closed bs
  have ones:=List.count_le_length (a:=true) (l:=bs)
  have forest:=forest_sizes bs
  omega

theorem clauses_bound (bs : List Bool) (nonempty : bs ≠ []) :
    (build bs).clauses+1≤ (build bs).variables := by
  have forest:=forest_sizes bs
  have pins:=pins_positive bs nonempty
  omega

/-- The odd count step is 2(2^a-1)+1, not a bounded numerical pattern. -/
theorem successor_count (a : Nat) : 2*(2^a-1)+1=2^(a+1)-1 := by
  have positive:=Nat.two_pow_pos a
  rw [Nat.pow_succ]
  omega

def digits (k : Nat) : List Bool :=
  if k<2 then [] else (k%2==1)::digits (k/2)
termination_by k
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem digits_value (k : Nat) (pos : 0<k) : value (digits k)=k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [digits]
    split
    · have one : k=1 := by omega
      subst k; rfl
    · have lower : 0<k/2 := by omega
      have smaller : k/2<k := Nat.div_lt_self pos (by decide)
      have tail:=ih (k/2) smaller lower
      by_cases odd : k%2=1
      · simp [odd,value,tail]; omega
      · have even : k%2=0 := by omega
        simp [even,value,tail]; omega

/-- The digit depth is precisely the floor-logarithm power interval. -/
theorem depth_range (bs : List Bool) : 2^bs.length≤ value bs ∧ value bs<2^(bs.length+1) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [List.length_cons,value,Nat.pow_succ] <;> omega

theorem all_arity_sizes (k : Nat) (pos : 0<k) :
    (build (digits k)).arity=k ∧
    (build (digits k)).variables+1=k+(digits k).length+(digits k).count true ∧
    (build (digits k)).variables+1≤ k+2*(digits k).length ∧
    2^(digits k).length≤ k ∧ k<2^((digits k).length+1) := by
  have count:=variables_closed (digits k)
  have bound:=size_bound (digits k)
  have depth:=depth_range (digits k)
  have same:=digits_value k pos
  rw [same] at count bound depth
  exact ⟨(arity (digits k)).trans same,count,bound.1,depth⟩

end NPFormal.ORRecurrence
