import NPFormal.CNFDisjoint
namespace NPFormal.CNFComponentBounds
open GadgetSubstitution CountCubes SupportCompression

/-- A finite residue certificate supplies exactly the prime-modulus property
    needed by count factorization. No external primality result is trusted. -/
structure PrimeModulus where
  value : Nat
  large : 1<value
  residues : ∀ r : Fin value, r.val≠0 → Nat.Coprime value r.val

def thirtyOne : PrimeModulus where
  value := 31
  large := by decide
  residues := by decide +kernel

theorem PrimeModulus.coprime (p : PrimeModulus) (v : Nat) (no : ¬p.value ∣ v) : Nat.Coprime p.value v := by
  have rpos : v%p.value≠0 := fun h => no (Nat.dvd_of_mod_eq_zero h)
  have h := p.residues ⟨v%p.value,Nat.mod_lt _ (by have := p.large; omega)⟩ rpos
  change Nat.gcd p.value v=1
  rw [Nat.gcd_rec]
  exact h.symm

def ClauseLower (p clauses maxWidth : Nat) : Prop :=
  ∀ (n q : Nat), 0<q → ∀ rows : Formula (Fin n), (∀ row ∈ rows, row.length≤maxWidth) →
    count (evaluate .cnf rows)=p*q → clauses≤rows.length

theorem not_divisible_small (p clauses maxWidth : Nat) (lower : ClauseLower p clauses maxWidth)
    (n : Nat) (rows : Formula (Fin n)) (width : ∀ row ∈ rows, row.length≤maxWidth)
    (few : rows.length<clauses) (positive : 0<count (evaluate .cnf rows)) :
    ¬p ∣ count (evaluate .cnf rows) := by
  rintro ⟨q,hq⟩
  have qp : 0<q := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at hq
    omega
  have h := lower n q qp rows width hq
  omega

/-- Prime-divisible model counts cannot split into two positive factors each
    using fewer clauses than the known minimum. The coordinate partition and
    all raw declared free bits are explicit in the model-product theorem. -/
theorem split_impossible (p : PrimeModulus) (clauses maxWidth : Nat)
    (lower : ClauseLower p.value clauses maxWidth)
    (n q : Nat) (qp : 0<q) (partition : Fin n → Bool)
    (lp : 0<size partition) (rp : 0<size (fun i => !partition i))
    (left right : Formula (Fin n))
    (usedLeft : ∀ row ∈ left, ∀ l ∈ row, partition l.var=true)
    (usedRight : ∀ row ∈ right, ∀ l ∈ row, (!partition l.var)=true)
    (wl : ∀ row ∈ left, row.length≤maxWidth) (wr : ∀ row ∈ right, row.length≤maxWidth)
    (fl : left.length<clauses) (fr : right.length<clauses)
    (models : count (evaluate .cnf (left++right))=p.value*q) : False := by
  let lc := compress partition lp left
  let rc := compress (fun i => !partition i) rp right
  have factor := CNFDisjoint.count_product partition lp rp left right usedLeft usedRight
  change count (evaluate .cnf (left++right))=count (evaluate .cnf lc)*count (evaluate .cnf rc) at factor
  have pos : 0<p.value*q := Nat.mul_pos (by have := p.large; omega) qp
  have lpos : 0<count (evaluate .cnf lc) := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.zero_mul,models] at factor
    omega
  have rpos : 0<count (evaluate .cnf rc) := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero,models] at factor
    omega
  have lf : lc.length<clauses := by
    simpa only [lc,compress,substitute,List.length_map] using fl
  have rf : rc.length<clauses := by
    simpa only [rc,compress,substitute,List.length_map] using fr
  have lw := substitution_width (rename partition lp) left maxWidth wl
  have rightWidth := substitution_width (rename (fun i => !partition i) rp) right maxWidth wr
  have lcop := p.coprime (count (evaluate .cnf lc))
    (not_divisible_small p.value clauses maxWidth lower _ lc lw lf lpos)
  have divisible : p.value ∣ count (evaluate .cnf lc)*count (evaluate .cnf rc) := factor ▸ ⟨q,models⟩
  exact not_divisible_small p.value clauses maxWidth lower _ rc rightWidth rf rpos (lcop.dvd_of_dvd_mul_left divisible)

end NPFormal.CNFComponentBounds
