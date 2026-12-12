import QuadraticBridge
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.QuadraticBridge
open BinaryILP IntegerSums SignedWidths

private theorem pair_distinct (p : Instance) (i : Fin p.terms.length) :
    Fin.castAdd p.terms.length (p.terms.get i).first ≠
      Fin.castAdd p.terms.length (p.terms.get i).second := by
  intro equal
  have less := (p.terms.get i).ordered
  have same := congrArg Fin.val equal
  change (p.terms.get i).first.val = (p.terms.get i).second.val at same
  omega

private theorem output_distinct {n q : Nat} (x : Fin n) (i : Fin q) :
    Fin.castAdd q x ≠ Fin.natAdd n i := by
  intro equal
  have same := congrArg Fin.val equal
  change x.val = n+i.val at same
  have valid := x.isLt
  omega

private def present (x : Int) : Int := if x=0 then 0 else 1

private theorem localized_support (p : Instance) (i : Fin p.terms.length) (r : ProductRows.Row) :
    rowNonzeros (localize p i r) = ProductRows.nonzeros r := by
  let a := Fin.castAdd p.terms.length (p.terms.get i).first
  let b := Fin.castAdd p.terms.length (p.terms.get i).second
  let z := Fin.natAdd p.n i
  let xs := List.finRange (p.n+p.terms.length)
  let nz (j : Fin (p.n+p.terms.length)) := decide ((localize p i r).coefficient j ≠ 0)
  have ab : a≠b := pair_distinct p i
  have az : a≠z := output_distinct _ _
  have bz : b≠z := output_distinct _ _
  have contribution (j : Fin (p.n+p.terms.length)) :
      bit (nz j) = delta a (present r.first) j + delta b (present r.second) j +
        delta z (present r.output) j := by
    change bit (decide (delta a r.first j+delta b r.second j+delta z r.output j ≠ 0)) = _
    by_cases ha : j=a
    · subst j; simp [delta,present,bit,ab,az]
    · by_cases hb : j=b
      · subst j; simp [delta,present,bit,ha,bz]
      · by_cases hz : j=z
        · subst j; simp [delta,present,bit,ha,hb]
        · simp [delta,present,bit,ha,hb,hz]
  have count := (bit_count xs nz).symm.trans (total_congr xs _ _ (fun j _ => contribution j))
  rw [total_add,total_add,total_point xs (List.nodup_finRange _) a (List.mem_finRange _),
    total_point xs (List.nodup_finRange _) b (List.mem_finRange _),
    total_point xs (List.nodup_finRange _) z (List.mem_finRange _)] at count
  change ((rowNonzeros (localize p i r) : Nat) : Int) =
    present r.first + present r.second + present r.output at count
  unfold present at count
  unfold ProductRows.nonzeros
  by_cases ha : r.first=0 <;> by_cases hb : r.second=0 <;> by_cases hz : r.output=0 <;>
    simp [ha,hb,hz] at count ⊢ <;> omega

def linearSupport (p : Instance) : Nat :=
  ((List.finRange p.n).filter (fun i => decide (p.linear i ≠ 0))).length

theorem objective_support (p : Instance) : rowNonzeros (objective p) = linearSupport p+p.terms.length := by
  unfold rowNonzeros linearSupport
  rw [finRange_add,List.filter_append,List.length_append,List.filter_map,List.filter_map]
  simp [Function.comp_def,objective,weights,Term.nonzero]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_finRange]

private theorem product_support (p : Instance) (two : Bool) (is : List (Fin p.terms.length)) :
    ((is.flatMap (fun i => (ProductRows.rows two).map (localize p i))).map rowNonzeros).sum =
      is.length*ProductRows.cost (ProductRows.rows two) := by
  induction is with
  | nil => simp
  | cons i rest ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    simp [List.map_map,Function.comp_def,localized_support,ProductRows.cost,Nat.add_mul,Nat.add_comm]

theorem support_count (p : Instance) (two : Bool) :
    nonzeros (output p two) = (if two then 7 else 8)*p.terms.length+linearSupport p := by
  change ((outputRows p two).map rowNonzeros).sum = _
  rw [outputRows,List.map_append,List.sum_append,product_support,List.length_finRange]
  cases two <;> simp [ProductRows.rows,ProductRows.unit_metrics,ProductRows.compact_metrics,
    Nat.mul_comm,objective_support] <;> omega

def objectiveTape (p : Instance) : List Int :=
  (List.finRange p.n).map p.linear ++ p.terms.map Term.coefficient

private theorem objective_tape (p : Instance) :
    coefficientData (p.n+p.terms.length) [objective p] = objectiveTape p := by
  have enumerate : (List.finRange p.terms.length).map p.terms.get = p.terms := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  simp only [coefficientData,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    finRange_add,List.map_append,List.map_map,Function.comp_def,objective,Fin.addCases_left,
    Fin.addCases_right,objectiveTape,weights]
  have coefficients := congrArg (List.map (Term.coefficient (n:=p.n))) enumerate
  simpa [List.map_map,Function.comp_def] using coefficients

private theorem coeff_width_two : width 2 = 3 := by
  change BinaryWidths.width 2 + 1 = 3
  rw [BinaryWidths.two]

theorem field_widths (p : Instance) (two : Bool) :
    (output p two).coefficientBits =
      max (fieldWidth (objectiveTape p)) (if p.terms.isEmpty then 1 else if two then 3 else 2) ∧
    (output p two).rhsBits =
      max (width (p.budget-p.constant)) (if p.terms.isEmpty then 1 else 2) := by
  let localRows := (List.finRange p.terms.length).flatMap (fun i => (ProductRows.rows two).map (localize p i))
  have noRows (empty : p.terms.isEmpty) : localRows = [] := by
    have length : p.terms.length=0 := by simpa [List.isEmpty_iff] using empty
    have noIndices : List.finRange p.terms.length = [] :=
      List.length_eq_zero_iff.mp (List.length_finRange.trans length)
    simp [localRows,noIndices]
  have coeffLocal : fieldWidth (coefficientData _ localRows) =
      (if p.terms.isEmpty then 1 else if two then 3 else 2) := by
    by_cases empty : p.terms.isEmpty
    · simp [noRows empty,empty,coefficientData,fieldWidth]
    · rw [ite_eq_right empty]
      let a := if two then 3 else 2
      apply Nat.le_antisymm
      · apply field_minimum _ a (by cases two <;> decide)
        intro c member
        obtain ⟨_,mem,j,rfl⟩ := (coefficient_member _ _).mp member
        obtain ⟨i,_,localMem⟩ := List.mem_flatMap.mp mem
        obtain ⟨r,piece,rfl⟩ := List.mem_map.mp localMem
        let x := Fin.castAdd p.terms.length (p.terms.get i).first
        let y := Fin.castAdd p.terms.length (p.terms.get i).second
        let z := Fin.natAdd p.n i
        have xy : x≠y := pair_distinct p i
        have xz : x≠z := output_distinct _ _
        have yz : y≠z := output_distinct _ _
        have actual : ProductRows.CoefficientsFit (ProductRows.rows two) a := by
          cases two
          · exact ProductRows.unit_metrics.2.2.1
          · exact ProductRows.compact_metrics.2.2.1
        have f := actual r piece
        have zero : fits 0 a := by cases two <;> decide
        change fits (delta x r.first j+delta y r.second j+delta z r.output j) a
        by_cases hx : j=x
        · subst j; simpa [delta,xy,xz] using f.1
        · by_cases hy : j=y
          · subst j; simpa [delta,hx,yz] using f.2.1
          · by_cases hz : j=z
            · subst j; simpa [delta,hx,hy] using f.2.2
            · simpa [delta,hx,hy,hz] using zero
      · have positive : 0<p.terms.length := by
          have h : p.terms≠[] := by simpa [List.isEmpty_iff] using empty
          exact Nat.pos_of_ne_zero (fun e => h (List.length_eq_zero_iff.mp e))
        let i : Fin p.terms.length := ⟨0,positive⟩
        let r : ProductRows.Row := if two then ⟨-1,-1,2,0⟩ else ⟨-1,0,1,0⟩
        have member : r ∈ ProductRows.rows two := by cases two <;> simp [r,ProductRows.rows,
          ProductRows.unit,ProductRows.compact]
        have actual : (if two then 2 else 1 : Int) ∈ coefficientData _ localRows :=
          (coefficient_member _ _).mpr ⟨localize p i r,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
            List.mem_map.mpr ⟨r,member,rfl⟩⟩,Fin.natAdd p.n i,by
              have x := Ne.symm (output_distinct (p.terms.get i).first i)
              have y := Ne.symm (output_distinct (p.terms.get i).second i)
              change (delta (Fin.castAdd p.terms.length (p.terms.get i).first) r.first (Fin.natAdd p.n i)+
                delta (Fin.castAdd p.terms.length (p.terms.get i).second) r.second (Fin.natAdd p.n i)+
                delta (Fin.natAdd p.n i) r.output (Fin.natAdd p.n i)) = _
              rw [show delta (Fin.castAdd p.terms.length (p.terms.get i).first) r.first
                (Fin.natAdd p.n i)=0 from ite_eq_right x,
                show delta (Fin.castAdd p.terms.length (p.terms.get i).second) r.second
                (Fin.natAdd p.n i)=0 from ite_eq_right y]
              cases two <;> simp [delta,r]⟩
        have lower := ((field_le _ _).mp (Nat.le_refl _)).2 _ actual
        cases two <;> simpa [one_width,coeff_width_two] using lower
  have rhsLocal : fieldWidth (rhsData localRows) = (if p.terms.isEmpty then 1 else 2) := by
    have small : ∀ b∈rhsData localRows, b= -1 ∨ b=0 ∨ b=1 := by
      intro b member
      obtain ⟨r,mem,rfl⟩ := (rhs_member _ _).mp member
      obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp mem
      obtain ⟨piece,seen,rfl⟩ := List.mem_map.mp inside
      cases two <;> simp [ProductRows.rows,ProductRows.unit,ProductRows.compact] at seen
      all_goals rcases seen with rfl|rfl|rfl <;> simp [localize]
    rw [field_ternary _ small]
    by_cases empty : p.terms.isEmpty
    · simp [noRows empty,empty,rhsData]
    · have h : p.terms≠[] := by simpa [List.isEmpty_iff] using empty
      let i : Fin p.terms.length :=
        ⟨0,Nat.pos_of_ne_zero (fun e => h (List.length_eq_zero_iff.mp e))⟩
      let r : ProductRows.Row := ⟨1,1,-1,1⟩
      have member : r ∈ ProductRows.rows two := by cases two <;> simp [r,ProductRows.rows,
        ProductRows.unit,ProductRows.compact]
      have seen : (1 : Int) ∈ rhsData localRows := (rhs_member _ _).mpr
        ⟨localize p i r,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨r,member,rfl⟩⟩,rfl⟩
      simp [empty,seen]
  change fieldWidth (coefficientData _ (localRows ++ [objective p])) = _ ∧
    fieldWidth (rhsData (localRows ++ [objective p])) = _
  simp only [coefficientData,List.flatMap_append, rhsData,List.map_append,field_append]
  change max (fieldWidth (coefficientData _ localRows))
    (fieldWidth (coefficientData _ [objective p])) = _ ∧
    max (fieldWidth (rhsData localRows)) (fieldWidth [(objective p).rhs]) = _
  rw [coeffLocal,rhsLocal,objective_tape,field_singleton,Nat.max_comm
    (if p.terms.isEmpty then 1 else if two then 3 else 2),Nat.max_comm (if p.terms.isEmpty then 1 else 2)]
  exact ⟨rfl,rfl⟩

theorem parameters (p : Instance) (two : Bool) :
    let m := (if two then 2 else 3)*p.terms.length+1
    let a := max (fieldWidth (objectiveTape p)) (if p.terms.isEmpty then 1 else if two then 3 else 2)
    let b := max (width (p.budget-p.constant)) (if p.terms.isEmpty then 1 else 2)
    let q := output p two
    q.n = p.n+p.terms.length ∧ q.rows.length = m ∧
    nonzeros q = (if two then 7 else 8)*p.terms.length+linearSupport p ∧
    q.coefficientBits = a ∧ q.rhsBits = b ∧
    payload q = m*((p.n+p.terms.length)*a+b) := by
  refine ⟨rfl,row_count p two,support_count p two,(field_widths p two).1,(field_widths p two).2,?_⟩
  have distribute (n m a b : Nat) : n*m*a+m*b=m*(n*a+b) := by
    rw [Nat.mul_add]
    congr 1
    ac_rfl
  simpa only [payload,row_count,(field_widths p two).1,(field_widths p two).2,
    show (output p two).n = p.n+p.terms.length from rfl] using
    distribute (p.n+p.terms.length) ((if two then 2 else 3)*p.terms.length+1)
      (output p two).coefficientBits (output p two).rhsBits

end NPFormal.QuadraticBridge
