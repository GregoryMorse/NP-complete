import PairFailures
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover
open ClauseFrontier FiniteRegions SetCoverILP
variable {n : Nat}

theorem label_inj (a b : Literal n) (eq : label a=label b) : a=b := by
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  have h := congrArg Fin.val eq
  cases x <;> cases y <;> simp [label] at h ⊢ <;> (first | exact Fin.ext h | omega)

theorem physical_width (t : Tape n) (simple : ∀ r∈t,r.Nodup) (j : Fin t.length) :
    card (List.finRange (n+n)) ((instanceOf t).incidence j) = (t.get j).length := by
  let ys := (t.get j).map label
  let xs := (List.finRange (n+n)).filter ((instanceOf t).incidence j)
  have nx : xs.Nodup := (List.nodup_finRange _).filter _
  have ny : ys.Nodup := (simple _ (List.get_mem _ _)).map _
    (fun a b ne eq => ne (label_inj a b eq))
  have perm : xs.Perm ys := (List.perm_ext_iff_of_nodup nx ny).mpr (by
    intro i
    change Fin (n+n) at i
    change (i∈(List.finRange (n+n)).filter fun k => decide (k ∈ ys)) ↔ i∈ys
    simp)
  exact perm.length_eq.trans (List.length_map _)

def incidences (p : SetInstance) := IndexedExactCover.incidences (matrix p)

theorem physical_cost (t : Tape n) (simple : ∀ r∈t,r.Nodup) :
    incidences (instanceOf t)=ClauseFrontier.occurrences t := by
  change mass (List.finRange t.length) (fun j => card (List.finRange (n+n))
    ((instanceOf t).incidence j))=_
  rw [mass_congr _ _ _ (physical_width t simple)]
  have read : (List.finRange t.length).map t.get=t := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  exact (congrArg List.sum ((List.map_map ..).symm.trans (congrArg (List.map List.length) read)))

theorem profile (p : CNF) :
    let c := direct.map p
    let h := hitting.map p
    c.rows=p.n+p.n ∧ h.elements=c.rows ∧ c.elements=(supports p).length ∧
    h.rows=c.elements ∧ c.bound=(p.n : Int) ∧ h.bound=c.bound ∧
    incidences c=ClauseFrontier.occurrences (supports p) ∧ incidences h=incidences c :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,physical_cost _ (clean_support p),transpose_incidences _⟩

/-- At the fixed choice coordinates any equivalent matrix has at least
as many obligations, incidences and as wide a largest obligation. -/
theorem budget_minimum (p : CNF) (ys : Tape p.n) (simple : ∀ r∈ys,r.Nodup)
    (cert : ∀ r∈supports p,∃ w,Failure (supports p) r w)
    (equiv : ∀ w,Covers (instanceOf (supports p)) w ↔ Covers (instanceOf ys) w) :
    (direct.map p).elements ≤ (instanceOf ys).elements ∧
    (hitting.map p).rows ≤ (transpose (instanceOf ys)).rows ∧
    incidences (direct.map p) ≤ incidences (instanceOf ys) ∧
    incidences (hitting.map p) ≤ incidences (transpose (instanceOf ys)) ∧
    width (supports p) ≤ width ys := by
  have h := semantic_optimum p ys cert (fun w => (interpreted _ w).symm.trans
    ((equiv w).trans (interpreted _ w)))
  have count : incidences (direct.map p) ≤ incidences (instanceOf ys) := by
    rw [(profile p).2.2.2.2.2.2.1,physical_cost ys simple]
    exact h.mass
  exact ⟨h.count,h.count,count,by
    rw [(profile p).2.2.2.2.2.2.2]
    exact Nat.le_trans count (Nat.le_of_eq (transpose_incidences _).symm),h.widest⟩

/-- The factor is paid once for the whole formula. -/
def tag : UniformReduction satProblem satProblem where
  map := CNFIndependentTag.emit
  factor _ := 2
  positive _ := by decide
  witnesses p := (CNFIndependentTag.lift p (WitnessEquiv.refl _)).symm.trans
    ((WitnessEquiv.refl _).product WitnessEquiv.boolFin)

variable {P Q : Problem}

def tagged (head : ParsimoniousReduction P satProblem)
    (endPoint : ParsimoniousReduction satProblem Q) : UniformReduction P Q :=
  (head.toUniform.trans tag).trans endPoint.toUniform

theorem factor_two (head : ParsimoniousReduction P satProblem)
    (endPoint : ParsimoniousReduction satProblem Q) (p : P.Instance) :
    (tagged head endPoint).factor p=2 := rfl

theorem strict_profile (p : CNF) :
    let c := (tagged (ParsimoniousReduction.refl _) direct).map p
    let h := (tagged (ParsimoniousReduction.refl _) hitting).map p
    c.rows=2*(p.n+1) ∧ h.elements=c.rows ∧ c.bound=((p.n+1 : Nat) : Int) ∧
      c.elements=(supports (CNFIndependentTag.emit p)).length ∧
      incidences c=ClauseFrontier.occurrences (supports (CNFIndependentTag.emit p)) := by
  refine ⟨?_,rfl,rfl,rfl,physical_cost _ (clean_support _)⟩
  exact (Nat.two_mul _).symm

end NPFormal.PairedCover
