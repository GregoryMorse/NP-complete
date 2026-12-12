import ProductRows
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.QuadraticBridge
open BinaryILP IntegerSums

structure Term (n : Nat) where
  first : Fin n
  second : Fin n
  coefficient : Int
  ordered : first.val < second.val
  nonzero : coefficient ≠ 0

structure Instance where
  n : Nat
  linear : Fin n → Int
  terms : List (Term n)
  constant : Int
  budget : Int

def weights (p : Instance) (i : Fin p.terms.length) : Int := (p.terms.get i).coefficient

def products (p : Instance) (w : Fin p.n → Bool) (i : Fin p.terms.length) : Bool :=
  w (p.terms.get i).first && w (p.terms.get i).second

def project (p : Instance) (w : Fin (p.n+p.terms.length) → Bool) (i : Fin p.n) : Bool :=
  w (Fin.castAdd p.terms.length i)

def extra (p : Instance) (w : Fin (p.n+p.terms.length) → Bool) (i : Fin p.terms.length) : Bool :=
  w (Fin.natAdd p.n i)

def lift (p : Instance) (w : Fin p.n → Bool) : Fin (p.n+p.terms.length) → Bool :=
  Fin.addCases w (products p w)

def value (p : Instance) (w : Fin p.n → Bool) : Int :=
  p.constant + dot (List.finRange p.n) p.linear w +
    dot (List.finRange p.terms.length) (weights p) (products p w)

def accepts (p : Instance) (w : Fin p.n → Bool) : Prop := value p w ≤ p.budget

def problem : Problem where
  Instance := Instance
  Witness p := Fin p.n → Bool
  valid := accepts

def localize (p : Instance) (i : Fin p.terms.length) (r : ProductRows.Row) : Row (p.n+p.terms.length) :=
  ⟨fun j =>
    delta (Fin.castAdd p.terms.length (p.terms.get i).first) r.first j +
    delta (Fin.castAdd p.terms.length (p.terms.get i).second) r.second j +
    delta (Fin.natAdd p.n i) r.output j, r.bound⟩

def objective (p : Instance) : Row (p.n+p.terms.length) :=
  ⟨Fin.addCases p.linear (weights p), p.budget-p.constant⟩

def outputRows (p : Instance) (two : Bool) : List (Row (p.n+p.terms.length)) :=
  (List.finRange p.terms.length).flatMap (fun i => (ProductRows.rows two).map (localize p i)) ++
    [objective p]

def output (p : Instance) (two : Bool) : BinaryILP.Instance :=
  pack (p.n+p.terms.length) (outputRows p two)

theorem localized_lhs (p : Instance) (i : Fin p.terms.length) (r : ProductRows.Row)
    (w : Fin (p.n+p.terms.length) → Bool) :
    (localize p i r).lhs w = ProductRows.lhs r (project p w (p.terms.get i).first)
      (project p w (p.terms.get i).second) (extra p w i) := by
  simp only [localize,Row.lhs,ProductRows.lhs,project,extra,dot_add]
  rw [dot_point _ (List.nodup_finRange _) _ (List.mem_finRange _),
    dot_point _ (List.nodup_finRange _) _ (List.mem_finRange _),
    dot_point _ (List.nodup_finRange _) _ (List.mem_finRange _)]

theorem finRange_add {n m : Nat} :
    List.finRange (n+m) =
      (List.finRange n).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd n) := by
  simp only [List.finRange,List.map_ofFn,Function.comp_def]
  exact List.ofFn_add

theorem objective_lhs (p : Instance) (w : Fin (p.n+p.terms.length) → Bool) :
    (objective p).lhs w = dot (List.finRange p.n) p.linear (project p w) +
      dot (List.finRange p.terms.length) (weights p) (extra p w) := by
  unfold objective Row.lhs dot total
  rw [finRange_add,List.map_append,List.sum_append]
  simp [List.map_map,Function.comp_def,project,extra]

theorem rows_iff (p : Instance) (two : Bool) (w : Fin (p.n+p.terms.length) → Bool) :
    BinaryILP.accepts (output p two) w ↔
      (∀ i, extra p w i = products p (project p w) i) ∧ accepts p (project p w) := by
  apply (BinaryILP.accepts_iff (output p two) w).trans
  change (∀ r ∈ outputRows p two, r.lhs w ≤ r.rhs) ↔ _
  have localRows (i : Fin p.terms.length) :
      (∀ r ∈ ProductRows.rows two, (localize p i r).lhs w ≤ (localize p i r).rhs) ↔
        extra p w i = products p (project p w) i := by
    simp only [localized_lhs,show ∀ r, (localize p i r).rhs = r.bound from fun _ => rfl,products]
    exact ProductRows.correct two _ _ _
  have budget (forced : ∀ i, extra p w i = products p (project p w) i) :
      (objective p).lhs w ≤ (objective p).rhs ↔ accepts p (project p w) := by
    rw [objective_lhs,show extra p w = products p (project p w) from funext forced]
    unfold objective accepts value
    simp only
    omega
  constructor
  · intro rows
    have forced (i : Fin p.terms.length) := (localRows i).mp (fun r member =>
      rows _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨r,member,rfl⟩⟩)))
    exact ⟨forced,(budget forced).mp (rows _ (List.mem_append_right _ (by simp)))⟩
  · rintro ⟨forced,accepted⟩ r member
    rcases List.mem_append.mp member with localMem | last
    · obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp localMem
      obtain ⟨piece,seen,rfl⟩ := List.mem_map.mp inside
      exact (localRows i).mpr (forced i) piece seen
    · obtain rfl : r = objective p := List.mem_singleton.mp last
      exact (budget forced).mpr accepted

theorem project_lift (p : Instance) (w : Fin p.n → Bool) : project p (lift p w) = w := by
  funext i
  simp [project,lift]

theorem extra_lift (p : Instance) (w : Fin p.n → Bool) (i : Fin p.terms.length) :
    extra p (lift p w) i = products p w i := by simp [extra,lift]

theorem lift_project (p : Instance) (w : Fin (p.n+p.terms.length) → Bool)
    (forced : ∀ i, extra p w i = products p (project p w) i) : lift p (project p w) = w := by
  funext j
  induction j using Fin.addCases with
  | left i => simp [lift,project]
  | right i => simpa [lift,extra] using (forced i).symm

def witnesses (p : Instance) (two : Bool) :
    WitnessEquiv (Solutions problem p) (Solutions BinaryILP.problem (output p two)) where
  encode w := by
    let word : Fin p.n → Bool := w.val
    refine ⟨lift p word,(rows_iff p two _).mpr ⟨?_,?_⟩⟩
    · intro i
      rw [extra_lift,project_lift]
    · rw [project_lift]
      exact w.property
  decode w := ⟨project p w.val,((rows_iff p two _).mp w.property).2⟩
  decode_encode w := Subtype.ext (project_lift p w.val)
  encode_decode w := Subtype.ext (lift_project p w.val ((rows_iff p two _).mp w.property).1)

def reduction : ParsimoniousReduction problem BinaryILP.problem where
  map p := output p false
  witnesses p := witnesses p false

def compactReduction : ParsimoniousReduction problem BinaryILP.problem where
  map p := output p true
  witnesses p := witnesses p true

private theorem product_row_count (p : Instance) (two : Bool) (is : List (Fin p.terms.length)) :
    (is.flatMap (fun i => (ProductRows.rows two).map (localize p i))).length =
      is.length*(ProductRows.rows two).length := by
  induction is with
  | nil => simp
  | cons i rest ih => simp [List.length_flatMap, List.map_const', Nat.add_mul, Nat.add_comm]

theorem row_count (p : Instance) (two : Bool) :
    (output p two).rows.length = (if two then 2 else 3)*p.terms.length+1 := by
  change (outputRows p two).length = _
  rw [outputRows,List.length_append,product_row_count,List.length_finRange]
  cases two <;> simp [ProductRows.rows,ProductRows.unit,ProductRows.compact,Nat.mul_comm]

end NPFormal.QuadraticBridge
