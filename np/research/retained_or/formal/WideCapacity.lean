import RetainedOR
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WideCapacity
open GadgetSubstitution RetainedCores RetainedORSize

/-- Deliberately count ordered residual words. The simpler count suffices
    for fixed-width growth and makes no normalization assumptions. -/
def words {A : Type} (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | d+1 => [] :: alphabet.flatMap (fun a => (words alphabet d).map (a :: ·))

theorem words_complete {A : Type} (alphabet : List A) (d : Nat) (row : List A)
    (included : ∀ a∈row,a∈alphabet) (width : row.length≤d) : row∈words alphabet d := by
  induction d generalizing row with
  | zero => have nil : row=[] := List.length_eq_zero_iff.mp (by omega); simp [nil,words]
  | succ d ih =>
    cases row with
    | nil => simp [words]
    | cons first tail =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨first,included first (by simp),List.mem_map.mpr ⟨tail,?_ ,rfl⟩⟩
      exact ih tail (fun a member => included a (List.mem_cons_of_mem _ member)) (by simp at width; omega)

theorem words_bound {A : Type} (alphabet : List A) (d : Nat) :
    (words alphabet d).length≤(alphabet.length+1)^d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    let base := alphabet.length+1
    have positive : 0<base^d := Nat.pow_pos (by omega)
    have mul := Nat.mul_le_mul_left alphabet.length ih
    change alphabet.length*(words alphabet d).length≤alphabet.length*base^d at mul
    simp only [words,List.length_cons,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat,Nat.pow_succ,Nat.mul_add,Nat.mul_one]
    change alphabet.length*(words alphabet d).length+1≤base^d*alphabet.length+base^d
    rw [Nat.mul_comm (base^d) alphabet.length]
    omega

def alphabet (h : Nat) : List (Signed (Fin h)) :=
  ((finEnumeration h).product BooleanGadgets.boolEnumeration).values.map (fun p => ⟨p.1,p.2⟩)

theorem alphabet_complete {h : Nat} (l : Signed (Fin h)) : l∈alphabet h :=
  List.mem_map.mpr ⟨(l.var,l.positive),
    ((finEnumeration h).product BooleanGadgets.boolEnumeration).complete _,by cases l; rfl⟩

theorem alphabet_length (h : Nat) : (alphabet h).length=2*h := by
  simp [alphabet,Enumeration.product_length,finEnumeration,BooleanGadgets.boolEnumeration,Nat.mul_comm]

private def withPort {k h : Nat} (row : List (Signed (Sum (Fin k) (Fin h)))) : Bool :=
  decide (0<(portRow row).length)

private theorem port_budget {k h : Nat} (core : Formula (Sum (Fin k) (Fin h))) (w : Nat)
    (width : ∀ row∈core,row.length≤w) :
    (core.flatMap portRow).length≤w*(core.filter withPort).length := by
  induction core with
  | nil => simp
  | cons row tail ih =>
    have head := row_partition row
    have cap := width row (by simp)
    have rest := ih (fun r hr => width r (List.mem_cons_of_mem _ hr))
    by_cases uses : 0<(portRow row).length
    · simp only [List.flatMap_cons,List.length_append,List.filter_cons,withPort,decide_eq_true_eq,
        ite_eq_left uses,List.length_cons,Nat.mul_succ]
      omega
    · simp only [List.flatMap_cons,List.length_append,List.filter_cons,withPort,decide_eq_true_eq,ite_eq_right uses]
      omega

theorem helper_bound {k h : Nat} (rows : Formula (Sum (Fin k) (Fin h))) (w : Nat)
    (valid : ZeroHot rows) (width : ∀ row∈rows,row.length≤w) : k≤w*(2*h+1)^(w-1) := by
  obtain ⟨core,sub,minimal,hot⟩ := RetainedCores.extract rows valid
  let active := core.filter withPort
  let residuals := active.map helperRow
  have bounded (row : List (Signed (Sum (Fin k) (Fin h)))) (found : row∈core) : row.length≤w :=
    width row (sub.subset found)
  have minimalResidual := helper_minimal core minimal
  have nodup := HelperCapacity.minimal_distinct _ _ minimalResidual
  have subsetCore : residuals.Sublist (core.map helperRow) := List.filter_sublist.map helperRow
  have unique := subsetCore.nodup nodup
  have capacity := unique.length_le_of_subset (l₂:=words (alphabet h) (w-1)) (by
    intro r found
    obtain ⟨raw,inActive,rfl⟩ := List.mem_map.mp found
    obtain ⟨member,seen⟩ := List.mem_filter.mp inActive
    have live : 0<(portRow raw).length := of_decide_eq_true seen
    have split := row_partition raw
    have cap := bounded raw member
    exact words_complete _ _ _ (fun l _ => alphabet_complete l) (by omega))
  have count := words_bound (alphabet h) (w-1)
  rw [alphabet_length] at count
  have activeCount : active.length≤(2*h+1)^(w-1) := by
    change (active.map helperRow).length≤_ at capacity
    simpa only [List.length_map] using Nat.le_trans capacity count
  exact Nat.le_trans (ports_count core hot) (Nat.le_trans (port_budget core w bounded) (Nat.mul_le_mul_left w activeCount))

theorem arbitrary_cnf {k h : Nat} (rows : Formula (Fin (k+h))) (w : Nat)
    (valid : RetainedOR.Projection (k:=k) (h:=h) rows) (bounded : ∀ row∈rows,row.length≤w) :
    k≤w*(2*h+1)^(w-1) := by
  have width : ClauseCosts.width (FiniteCNFSlices.split (b:=k) (h:=h) rows)≤w := by
    rw [FiniteCNFSlices.split,ClauseCosts.width_substitute]
    exact (ClauseCosts.width_le _ _).mpr bounded
  exact helper_bound _ w (RetainedOR.zero_hot rows valid) ((ClauseCosts.width_le _ _).mp width)

end NPFormal.WideCapacity
