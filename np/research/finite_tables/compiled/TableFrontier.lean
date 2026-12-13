import TableMinimum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace ClauseTables
open NPFormal FiniteDomainTables FirstTrueStar

variable {p : CNF} {c : Nat} (r : Rival p c)

def shortest (p : CNF) (c : Nat) : Option (Idx p c) :=
  if has : List.finRange (large p c).length≠[] then
    some ((List.finRange _).minOn (width p c) has)
  else none

def tagged (p : CNF) (c : Nat) (saveVariable : Bool) : Plan p c :=
  match (if saveVariable then shortest p c else none) with
  | none => baseline p c 1
  | some i => twice p c i

theorem cost_mono {d e : Nat} (le : d≤e) : cost d≤cost e :=
  Nat.add_le_add (Nat.mul_le_mul le le)
    (Nat.div_le_div_right (Nat.mul_le_mul le (Nat.sub_le_sub_right le 1)))

theorem narrowest (j : Idx p c) : ∃ u,shortest p c=some u ∧ width p c u≤width p c j := by
  have has : List.finRange (large p c).length≠[] :=
    fun h => by have mem := List.mem_finRange j; rw [h] at mem; contradiction
  rw [shortest,dite_eq_left has]
  exact ⟨_,rfl,List.apply_minOn_le_of_mem (f:=width p c) (List.mem_finRange j)⟩

theorem internal (ok : Supports r) (mult : Multiple r) :
    (measure (tagged p c true).emit).le (competitor r 0) := by
  obtain ⟨j,h⟩ := strictBlock r mult
  have many (i : Idx p c) : Enough (r i) ((twice p c j).copies i) := by
    by_cases same : j=i
    · subst i
      simpa [twice,SubsetChoices.multiplicity] using h
    · simpa [twice,SubsetChoices.multiplicity,same] using enoughOne (r i) (ok i)
  have bound : (measure (twice p c j).emit).le (competitor r 0) := general r _ ok many
  obtain ⟨u,choice,le⟩ := narrowest j
  have cheaper := cost_mono le
  simp only [tagged,ite_true,choice]
  rw [boostSize] at bound ⊢
  simp only [competitor,Size.le,shape] at bound ⊢
  omega

/-- All Boolean free coordinates and every internal product with at
    least two extensions are covered by these two costs. -/
theorem frontier (ok : Supports r) (b : Nat) (strict : 0<b ∨ Multiple r) :
    ∃ choice : Bool,(measure (tagged p c choice).emit).le (competitor r b) := by
  by_cases h : 0<b
  · exact ⟨false,baseMinimum r ok h⟩
  have z : b=0 := by omega
  subst b
  exact ⟨true,internal r ok (strict.resolve_left h)⟩

theorem trade (cap : 2≤c) (u : Idx p c) (chosen : shortest p c=some u) :
    let a := measure (tagged p c false).emit
    let b := measure (tagged p c true).emit
    b.vars+1=a.vars ∧ a.domain<b.domain ∧ a.tuples<b.tuples ∧ a.cells<b.cells ∧
    a.constraints=b.constraints ∧ a.incidence=b.incidence := by
  have big := wide p c u
  have positive : 0<cost (width p c u) :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (Nat.le_add_right _ _)
  simp only [tagged,ite_true,chosen,Bool.false_eq_true,ite_false,boostSize]
  simp only [Plan.measured,model,baseline,Nat.mul_one,Nat.one_mul,shape,totalRows]
  rw [show (fun i => width p c i)=width p c from rfl]
  exact ⟨by omega,by omega,by omega,by omega,trivial,trivial⟩

theorem noStar (h : shortest p c=none) : tagged p c true=tagged p c false := by simp [tagged,h]

end ClauseTables
