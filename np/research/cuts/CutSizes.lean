import CutBridge
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CutBridge
open BinaryILP IntegerSums SignedWidths

def pinCount (p : Instance) : Nat := if 0<p.n then 1 else 0

private theorem endpoints_distinct (p : Instance) (i : Fin p.edges.length) :
    Fin.castAdd p.edges.length (p.edges.get i).first ≠
    Fin.castAdd p.edges.length (p.edges.get i).second := by
  intro eq
  have less := (p.edges.get i).ordered
  have same := congrArg Fin.val eq
  change (p.edges.get i).first.val = (p.edges.get i).second.val at same
  omega

private theorem flag_ne {n e : Nat} (j : Fin n) (i : Fin e) :
    Fin.castAdd e j ≠ Fin.natAdd n i := by
  intro eq
  have lt := j.isLt
  have same := congrArg Fin.val eq
  change j.val=n+i.val at same
  omega

private theorem output_size {α : Type} (ls : List α) (f : α → Nat) (k : Nat)
    (same : ∀ a ∈ ls, f a=k) : (ls.map f).sum = k*ls.length := by
  induction ls with
  | nil => simp
  | cons a rest ih =>
    have restValue := ih (fun u mem => same u (List.mem_cons_of_mem _ mem))
    simp [same a (by simp),restValue,Nat.mul_add,Nat.add_comm]

private theorem local_data (p : Instance) (exact : Bool) (i : Fin p.edges.length)
    (r : ProductRows.Row) (mem : r∈CutRows.rows exact) :
    rowNonzeros (localize p i r)=3 ∧
    ∀ j, (localize p i r).coefficient j= -1 ∨ (localize p i r).coefficient j=0 ∨
      (localize p i r).coefficient j=1 := by
  obtain ⟨ra,rb,rc,_⟩ := CutRows.weights exact r mem
  let a := Fin.castAdd p.edges.length (p.edges.get i).first
  let b := Fin.castAdd p.edges.length (p.edges.get i).second
  let z := Fin.natAdd p.n i
  have ab : a≠b := endpoints_distinct p i
  have az : a≠z := flag_ne _ _
  have bz : b≠z := flag_ne _ _
  let c := (localize p i r).coefficient
  have cAt (j : Fin (p.n+p.edges.length)) :
      c j = if j=a then r.first else if j=b then r.second else if j=z then r.output else 0 := by
    change delta a r.first j+delta b r.second j+delta z r.output j = _
    by_cases ha : j=a
    · subst j; simp [delta,ab,az]
    · by_cases hb : j=b
      · subst j; simp [delta,ha,bz]
      · by_cases hz : j=z
        · subst j; simp [delta,Ne.symm az,Ne.symm bz]
        · simp [delta,ha,hb,hz]
  have support j : c j ≠ 0 ↔ j∈[a,b,z] := by
    have ha : r.first≠0 := by rcases ra with h|h <;> rw [h] <;> decide
    have hb : r.second≠0 := by rcases rb with h|h <;> rw [h] <;> decide
    have hz : r.output≠0 := by rcases rc with h|h <;> rw [h] <;> decide
    rw [cAt]
    by_cases x : j=a <;> by_cases y : j=b <;> by_cases v : j=z <;>
      simp [List.mem_cons,List.mem_nil_iff,x,y,v,ha,hb,hz,Ne.symm ab,Ne.symm az,Ne.symm bz]
  have perm : ((List.finRange (p.n+p.edges.length)).filter (fun j => decide (c j≠0))).Perm
      [a,b,z] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp [ab,az,bz])).mpr
    intro j
    simp [List.mem_filter,support]
  refine ⟨perm.length_eq,?_⟩
  intro j
  change c j = -1 ∨ c j = 0 ∨ c j = 1
  rw [cAt]
  split
  · exact ra.imp_right Or.inr
  · split
    · exact rb.imp_right Or.inr
    · split
      · exact rc.imp_right Or.inr
      · exact Or.inr (Or.inl rfl)

theorem block_length (p : Instance) (exact : Bool) :
    (blocks p exact).length = (if exact then 4 else 2)*p.edges.length := by
  simp [blocks,List.length_flatMap,List.map_const',List.sum_replicate_nat,CutRows.length_rows,Nat.mul_comm]

private theorem block_mem (p : Instance) (exact : Bool) (r : Row (p.n+p.edges.length))
    (mem : r∈blocks p exact) :
    ∃ i, ∃ localRow∈CutRows.rows exact, localize p i localRow=r := by
  obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨localRow,there,eq⟩ := List.mem_map.mp inside
  exact ⟨i,localRow,there,eq⟩

theorem block_support (p : Instance) (exact : Bool) :
    ((blocks p exact).map rowNonzeros).sum = (if exact then 12 else 6)*p.edges.length := by
  rw [output_size _ _ 3 (fun r mem => by
    obtain ⟨i,localRow,there,rfl⟩ := block_mem p exact r mem
    exact (local_data p exact i localRow there).1),block_length]
  cases exact <;> simp [← Nat.mul_assoc]

theorem anchor_length (p : Instance) : (anchorRows p).length = pinCount p := by
  by_cases h : 0<p.n <;> simp [anchorRows,pinCount,h]

private theorem anchor_support (p : Instance) :
    ((anchorRows p).map rowNonzeros).sum = pinCount p := by
  by_cases h : 0<p.n
  · simp [anchorRows,pinCount,h,rowNonzeros,anchor,delta]
    have perm : ((List.finRange (p.n+p.edges.length)).filter
        (fun i => decide (i=Fin.castAdd p.edges.length ⟨0,h⟩))).Perm
        [Fin.castAdd p.edges.length ⟨0,h⟩] := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
      intro i
      simp
    exact perm.length_eq
  · simp [anchorRows,pinCount,h]

private theorem threshold_support (p : Instance) : rowNonzeros (thresholdRow p)=p.edges.length := by
  unfold rowNonzeros
  rw [QuadraticBridge.finRange_add,List.filter_append,List.length_append,List.filter_map,List.filter_map]
  simp [Function.comp_def,thresholdRow]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_finRange]
  rw [show (List.finRange p.n).filter (fun _ => false) = [] from List.filter_eq_nil_iff.mpr (by simp)]
  simp

theorem row_count (p : Instance) (exact : Bool) :
    (output p exact).rows.length = (if exact then 4 else 2)*p.edges.length+pinCount p+1 := by
  change (blocks p exact ++ anchorRows p ++ [thresholdRow p]).length = _
  rw [List.length_append,List.length_append,block_length,anchor_length]
  rfl

theorem support_count (p : Instance) (exact : Bool) :
    nonzeros (output p exact) = (if exact then 13 else 7)*p.edges.length+pinCount p := by
  change ((blocks p exact ++ anchorRows p ++ [thresholdRow p]).map rowNonzeros).sum = _
  simp only [List.map_append,List.sum_append,block_support,anchor_support,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,threshold_support]
  cases exact <;> simp <;> omega

private theorem anchor_coeff (p : Instance) (r : Row (p.n+p.edges.length)) (mem : r∈anchorRows p) :
    ∀ j, r.coefficient j=0 ∨ r.coefficient j=1 := by
  by_cases h : 0<p.n <;> simp [anchorRows,h] at mem
  obtain rfl := mem
  intro j
  simp [anchor,delta]
  exact (Classical.em _).symm

private theorem threshold_coeff (p : Instance) (j : Fin (p.n+p.edges.length)) :
    (thresholdRow p).coefficient j= -1 ∨ (thresholdRow p).coefficient j=0 := by
  induction j using Fin.addCases with
  | left i => simp [thresholdRow]
  | right i => simp [thresholdRow]

private theorem relationRows (p : Instance) (exact : Bool) :
    ∀ r ∈ blocks p exact ++ anchorRows p, r.rhs=0 ∨ r.rhs=2 := by
  intro r mem
  rcases List.mem_append.mp mem with left|right
  · obtain ⟨i,block,there,rfl⟩ := block_mem p exact r left
    exact (CutRows.weights exact block there).2.2.2
  · by_cases h : 0<p.n <;> simp [anchorRows,h] at right
    obtain rfl := right
    exact Or.inl rfl

private theorem width_two_value : width (2 : Int)=3 := by
  change BinaryWidths.width 2+1=3
  rw [BinaryWidths.two]

theorem widths (p : Instance) (exact : Bool) :
    (output p exact).coefficientBits = (if 0<p.n then 2 else 1) ∧
    (output p exact).rhsBits = max (width (-p.threshold)) (if p.edges.isEmpty then 1 else 3) := by
  constructor
  · change fieldWidth (coefficientData _ (blocks p exact ++ anchorRows p ++ [thresholdRow p])) = _
    have coeffSmall : ∀ z ∈ coefficientData _ (blocks p exact ++ anchorRows p ++ [thresholdRow p]),
        z= -1 ∨ z=0 ∨ z=1 := by
      intro z mem
      obtain ⟨r,there,j,rfl⟩ := (coefficient_member _ _).mp mem
      rcases List.mem_append.mp there with left|right
      · rcases List.mem_append.mp left with fromBlock|fromAnchor
        · obtain ⟨i,localRow,inside,rfl⟩ := block_mem p exact r fromBlock
          exact (local_data p exact i localRow inside).2 j
        · exact Or.inr (anchor_coeff p r fromAnchor j)
      · obtain rfl := List.mem_singleton.mp right
        exact (threshold_coeff p j).imp_right Or.inl
    rw [field_ternary _ coeffSmall]
    by_cases h : 0<p.n
    · have mem : (1 : Int)∈coefficientData _ (blocks p exact ++ anchorRows p ++ [thresholdRow p]) :=
        (coefficient_member _ _).mpr ⟨anchor p h,List.mem_append_left _
          (List.mem_append_right _ (by simp [anchorRows,h])),
          Fin.castAdd p.edges.length ⟨0,h⟩,by simp [anchor,delta]⟩
      rw [ite_eq_left h,ite_eq_left mem]
    · have empty : p.edges=[] := by
        cases e : p.edges with
        | nil => rfl
        | cons i rest =>
          have lt := i.first.isLt
          omega
      have noColumns : p.n+p.edges.length=0 := by simp [empty]; omega
      have absent : (1 : Int) ∉ coefficientData _ (blocks p exact ++ anchorRows p ++ [thresholdRow p]) := by
        intro mem
        obtain ⟨_,_,j,_⟩ := (coefficient_member _ _).mp mem
        have lt := j.isLt
        omega
      rw [ite_eq_right h,ite_eq_right absent]
  · change fieldWidth (rhsData (blocks p exact ++ anchorRows p ++ [thresholdRow p])) = _
    rw [show rhsData (blocks p exact ++ anchorRows p ++ [thresholdRow p]) =
      rhsData (blocks p exact ++ anchorRows p) ++ [-p.threshold] from List.map_append]
    rw [field_append,field_singleton,Nat.max_comm]
    have small : ∀ b∈rhsData (blocks p exact ++ anchorRows p), b=0 ∨ b=2 := by
      intro b mem
      obtain ⟨r,there,rfl⟩ := (rhs_member _ _).mp mem
      exact relationRows p exact r there
    congr 1
    by_cases empty : p.edges.isEmpty
    · have e : p.edges=[] := List.isEmpty_iff.mp empty
      have none : List.finRange p.edges.length = [] :=
        List.length_eq_zero_iff.mp (by simp [e])
      have noBlocks : blocks p exact=[] := by simp [blocks,none]
      by_cases h : 0<p.n <;> simp [empty,noBlocks,anchorRows,h,rhsData,anchor,fieldWidth,zero_width]
    · have len : 0<p.edges.length := by
        have e : p.edges≠[] := by simpa [List.isEmpty_iff] using empty
        exact Nat.pos_of_ne_zero (fun eq => e (List.length_eq_zero_iff.mp eq))
      let i : Fin p.edges.length := ⟨0,len⟩
      let r : ProductRows.Row := ⟨1,1,1,2⟩
      have present : (2 : Int)∈rhsData (blocks p exact ++ anchorRows p) :=
        (rhs_member _ _).mpr ⟨localize p i r,List.mem_append_left _
          (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr
            ⟨r,CutRows.sum_cap_member exact,rfl⟩⟩),rfl⟩
      simp only [empty,ite_false]
      apply Nat.le_antisymm
      · apply (field_le _ _).mpr
        refine ⟨by decide,?_⟩
        intro b mem
        rcases small b mem with rfl|rfl <;> simp [zero_width,width_two_value]
      · have lb := ((field_le _ _).mp (Nat.le_refl _)).2 2 present
        rwa [width_two_value] at lb

theorem parameters (p : Instance) (exact : Bool) :
    let m := (if exact then 4 else 2)*p.edges.length+pinCount p+1
    let a := if 0<p.n then 2 else 1
    let b := max (width (-p.threshold)) (if p.edges.isEmpty then 1 else 3)
    let q := output p exact
    q.n = p.n+p.edges.length ∧ q.rows.length = m ∧
    nonzeros q = (if exact then 13 else 7)*p.edges.length+pinCount p ∧
    q.coefficientBits = a ∧ q.rhsBits = b ∧ payload q = m*((p.n+p.edges.length)*a+b) := by
  refine ⟨rfl,row_count p exact,support_count p exact,(widths p exact).1,(widths p exact).2,?_⟩
  have distribute (n m a b : Nat) : n*m*a+m*b=m*(n*a+b) := by
    rw [Nat.mul_add]
    congr 1
    ac_rfl
  simpa only [payload,row_count,(widths p exact).1,(widths p exact).2,
    show (output p exact).n = p.n+p.edges.length from rfl] using
    distribute (p.n+p.edges.length) ((if exact then 4 else 2)*p.edges.length+pinCount p+1)
      (output p exact).coefficientBits (output p exact).rhsBits

end NPFormal.CutBridge
