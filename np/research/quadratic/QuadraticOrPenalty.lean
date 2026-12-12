import NPFormal.PalomarBridge
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.QuadraticOrPenalty

def bit (a : Bool) : Int := if a then 1 else 0

structure Polynomial where
  constant : Int
  a : Int
  b : Int
  z : Int
  ab : Int
  az : Int
  bz : Int

def Polynomial.value (p : Polynomial) (a b z : Bool) : Int :=
  p.constant+p.a*bit a+p.b*bit b+p.z*bit z+p.ab*bit a*bit b+p.az*bit a*bit z+p.bz*bit b*bit z

def Correct (p : Polynomial) : Prop :=
  ∀ a b z, 0≤p.value a b z ∧ (p.value a b z=0 ↔ z=(a || b))

def direct : Polynomial := ⟨0,1,1,1,1,-2,-2⟩

theorem direct_correct : Correct direct := by
  intro a b z
  cases a <;> cases b <;> cases z <;> decide

theorem coefficient_form (p : Polynomial) (correct : Correct p) :
    p.constant=0 ∧ p.ab=p.z ∧ p.az= -p.a-p.z ∧ p.bz= -p.b-p.z ∧
      1≤p.a ∧ 1≤p.b ∧ 1≤p.z := by
  have zero := (correct false false false).2.mpr rfl
  have one := (correct true false true).2.mpr rfl
  have two := (correct false true true).2.mpr rfl
  have both := (correct true true true).2.mpr rfl
  have aNe : p.value true false false ≠ 0 := fun h => Bool.noConfusion ((correct _ _ _).2.mp h)
  have bNe : p.value false true false ≠ 0 := fun h => Bool.noConfusion ((correct _ _ _).2.mp h)
  have zNe : p.value false false true ≠ 0 := fun h => Bool.noConfusion ((correct _ _ _).2.mp h)
  have aPos := (correct true false false).1
  have bPos := (correct false true false).1
  have zPos := (correct false false true).1
  simp [Polynomial.value,bit] at zero one two both aNe bNe zNe aPos bPos zPos
  exact ⟨zero,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem form_suffices (p : Polynomial) (zero : p.constant=0) (ab : p.ab=p.z)
    (az : p.az= -p.a-p.z) (bz : p.bz= -p.b-p.z) (a : 1≤p.a) (b : 1≤p.b) (z : 1≤p.z) :
    Correct p := by
  intro x y out
  cases x <;> cases y <;> cases out <;>
    simp [Polynomial.value,bit,zero,ab,az,bz] <;> omega

def Polynomial.coefficients (p : Polynomial) : List Int := [p.a,p.b,p.z,p.ab,p.az,p.bz]

def Polynomial.mass (p : Polynomial) : Nat := (p.coefficients.map Int.natAbs).sum

def Polynomial.magnitude (p : Polynomial) : Nat := (p.coefficients.map Int.natAbs).foldr max 0

theorem coefficient_minimum (p : Polynomial) (correct : Correct p) :
    (p.coefficients.filter (fun x => x != 0)).length = 6 ∧ 8≤p.mass ∧ 2≤p.magnitude := by
  obtain ⟨_,ab,az,bz,a,b,z⟩ := coefficient_form p correct
  have anz : p.a≠0 := by omega
  have bnz : p.b≠0 := by omega
  have znz : p.z≠0 := by omega
  have abnz : p.ab≠0 := by omega
  have aznz : p.az≠0 := by omega
  have bznz : p.bz≠0 := by omega
  refine ⟨by simp [Polynomial.coefficients,anz,bnz,znz,abnz,aznz,bznz],?_,?_⟩
  · simp only [Polynomial.mass,Polynomial.coefficients,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  · have azLarge : 2≤p.az.natAbs := by omega
    change 2 ≤ max p.a.natAbs
      (max p.b.natAbs (max p.z.natAbs (max p.ab.natAbs (max p.az.natAbs (max p.bz.natAbs 0)))))
    exact Nat.le_trans azLarge (by omega)

theorem minima_attained :
    Correct direct ∧ (direct.coefficients.filter (fun x => x != 0)).length=6 ∧
      direct.mass=8 ∧ direct.magnitude=2 := ⟨direct_correct,by decide,by decide,by decide⟩

def terminal (a b : Bool) : Int := (1-bit a)*(1-bit b)

theorem terminal_correct (a b : Bool) : 0≤terminal a b ∧ (terminal a b=0 ↔ (a || b)=true) := by
  cases a <;> cases b <;> decide

def Gate (V : Type) := V × V × V

def tapeEnergy {V : Type} (read : V → Bool) (gates : List (Gate V)) : Int :=
  (gates.map (fun (a,b,z) => direct.value (read a) (read b) (read z))).sum

theorem tape_zero {V : Type} (read : V → Bool) (gates : List (Gate V)) :
    0≤tapeEnergy read gates ∧
      (tapeEnergy read gates=0 ↔ ∀ (a b z : V), (a,b,z)∈gates → read z=(read a || read b)) := by
  induction gates with
  | nil =>
    simp [tapeEnergy]
    exact fun _ _ _ found => nomatch found
  | cons g rest ih =>
    obtain ⟨a,b,z⟩ := g
    have cell := direct_correct (read a) (read b) (read z)
    change 0 ≤ direct.value (read a) (read b) (read z)+tapeEnergy read rest ∧ _
    have sum : tapeEnergy read ((a,b,z)::rest) =
        direct.value (read a) (read b) (read z)+tapeEnergy read rest := rfl
    rw [sum]
    refine ⟨by omega,?_⟩
    constructor
    · intro zero x y t present
      rcases List.mem_cons.mp present with this|later
      · cases this
        exact cell.2.mp (by omega)
      · exact (ih.2.mp (by omega)) x y t later
    · intro satisfies
      have h := cell.2.mpr (satisfies a b z List.mem_cons_self)
      have tail := ih.2.mpr (fun x y t found => satisfies x y t (List.mem_cons_of_mem _ found))
      omega

def suffixEnergy (read : Int → Bool) (a : Int) (next : Nat) : List Int → Int
  | [] => 1-bit (read a)
  | [b] => terminal (read a) (read b)
  | b::c::rest => direct.value (read a) (read b) (read next) +
    suffixEnergy read next (next+1) (c::rest)

def suffixTruth (read : Int → Bool) (a : Int) (next : Nat) : List Int → Bool
  | [] => read a
  | [b] => read a || read b
  | b::c::rest => (read next == (read a || read b)) && suffixTruth read next (next+1) (c::rest)

theorem suffix_correct (read : Int → Bool) (a : Int) (next : Nat) (rest : List Int) :
    0≤suffixEnergy read a next rest ∧ (suffixEnergy read a next rest=0 ↔ suffixTruth read a next rest=true) := by
  induction rest generalizing a next with
  | nil => cases h : read a <;> simp [suffixEnergy,suffixTruth,bit,h]
  | cons b rest ih =>
    cases rest with
    | nil => exact terminal_correct (read a) (read b)
    | cons c tail =>
      have cell := direct_correct (read a) (read b) (read next)
      have later := ih next (next+1)
      simp only [suffixEnergy,suffixTruth,Bool.and_eq_true,beq_iff_eq]
      refine ⟨by omega,⟨fun h => ⟨cell.2.mp (by omega),later.2.mp (by omega)⟩,?_⟩⟩
      rintro ⟨gate,rest⟩
      have z := cell.2.mpr gate
      have tail := later.2.mpr rest
      omega

def clauseEnergy (read : Int → Bool) (next : Nat) (clause : List Int) : Int :=
  match clause with | [] => 1 | a::rest => suffixEnergy read a next rest

def formulaEnergy (read : Int → Bool) (next : Nat) : List (List Int) → Int
  | [] => 0
  | clause::clauses => clauseEnergy read next clause + formulaEnergy read (next+(clause.length-2)) clauses

def clauseTruth (read : Int → Bool) (next : Nat) (clause : List Int) : Bool :=
  match clause with | [] => false | a::rest => suffixTruth read a next rest

def formulaTruth (read : Int → Bool) (next : Nat) : List (List Int) → Bool
  | [] => true
  | clause::clauses => clauseTruth read next clause && formulaTruth read (next+(clause.length-2)) clauses

theorem clause_correct (read : Int → Bool) (next : Nat) (clause : List Int) :
    0≤clauseEnergy read next clause ∧ (clauseEnergy read next clause=0 ↔ clauseTruth read next clause=true) := by
  cases clause with
  | nil => simp [clauseEnergy,clauseTruth]
  | cons a rest => exact suffix_correct read a next rest

theorem formula_correct (read : Int → Bool) (next : Nat) (clauses : List (List Int)) :
    0≤formulaEnergy read next clauses ∧ (formulaEnergy read next clauses=0 ↔ formulaTruth read next clauses=true) := by
  induction clauses generalizing next with
  | nil => simp [formulaEnergy,formulaTruth]
  | cons clause clauses ih =>
    have head := clause_correct read next clause
    have tail := ih (next+(clause.length-2))
    simp only [formulaEnergy,formulaTruth,Bool.and_eq_true]
    refine ⟨by omega,⟨fun h => ⟨head.2.mp (by omega),tail.2.mp (by omega)⟩,?_⟩⟩
    rintro ⟨x,y⟩
    have x0 := head.2.mpr x
    have y0 := tail.2.mpr y
    omega

end NPFormal.QuadraticOrPenalty
