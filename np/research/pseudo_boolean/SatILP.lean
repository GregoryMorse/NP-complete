import ClausalPseudoBoolean
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatILP
open BinaryILP ClausalPseudoBoolean

def output (p : CNF) : BinaryILP.Instance := pack p.n (p.clauses.map row)

theorem semantics (p : CNF) (w : Fin p.n → Bool) : p.Satisfied w ↔ BinaryILP.accepts (output p) w :=
  (ClausalPseudoBoolean.semantics p w).trans (PseudoBooleanBridge.upper_iff (output p) w).symm

def sat : ParsimoniousReduction satProblem BinaryILP.problem where
  map := output
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (semantics p)

def three : ParsimoniousReduction NumericRoutes.threeSatProblem BinaryILP.problem where
  map p := output p.val
  witnesses p := sat.witnesses p.val

theorem row_entry (p : CNF) (i : Fin p.clauses.length) (j : Fin p.n) :
    let c := p.clauses.get i
    ((output p).rows.get (Fin.cast (List.length_map _).symm i)).coefficient j =
      ((c.filter (fun l => l.index==j && !l.positive)).length : Int) -
        (c.filter (fun l => l.index==j && l.positive)).length := by
  have fits : i.val<(p.clauses.map row).length := by simp
  change ((p.clauses.map row)[i.val]'fits).coefficient j=_
  rw [List.getElem_map]
  exact row_data _ _

theorem dimensions (p : CNF) : (output p).n=p.n ∧ (output p).rows.length=p.clauses.length ∧
    nonzeros (output p)=(p.clauses.map (fun c => rowNonzeros (row c))).sum ∧
    payload (output p)=p.clauses.length*(p.n*(output p).coefficientBits+(output p).rhsBits) := by
  refine ⟨rfl,List.length_map _,by simp [nonzeros,output,pack,List.map_map,Function.comp_def],?_⟩
  simp [payload,output,pack,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm]

theorem field_minima (p : CNF) (a b : Nat) (grownA : 0<a) (grownB : 0<b)
    (left : ∀ r∈(output p).rows,∀ j,SignedWidths.fits (r.coefficient j) a)
    (right : ∀ r∈(output p).rows,SignedWidths.fits r.rhs b) :
    (output p).coefficientBits≤a ∧ (output p).rhsBits≤b ∧
    payload (output p)≤p.clauses.length*(p.n*a+b) := by
  have fitsA : (output p).coefficientBits≤a := by
    apply SignedWidths.field_minimum _ a grownA
    intro z h
    obtain ⟨r,hr,j,rfl⟩ := (coefficient_member (output p).rows z).mp h
    exact left _ hr _
  have fitsB : (output p).rhsBits≤b := by
    apply SignedWidths.field_minimum _ b grownB
    intro z h
    obtain ⟨r,hr,rfl⟩ := (rhs_member (output p).rows z).mp h
    exact right _ hr
  refine ⟨fitsA,fitsB,?_⟩
  rw [(dimensions p).2.2.2]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ fitsA) fitsB)

end NPFormal.SatILP
