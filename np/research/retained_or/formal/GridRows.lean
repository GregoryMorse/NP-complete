import AxisRows
import NPFormal.GridSelection
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GridRows
open GadgetSubstitution

abbrev Cell (r s : Nat) := Fin (r+2) × Fin (s+2)
abbrev Variable (k r s : Nat) := Sum (Fin k) (Sum (AxisRows.Variable r) (AxisRows.Variable s))

def rowChoice {k r s : Nat} (i : Fin (r+2)) : Variable k r s := .inr (.inl (.inl i))
def colChoice {k r s : Nat} (i : Fin (s+2)) : Variable k r s := .inr (.inr (.inl i))
def rowPrefix {k r s : Nat} (i : Fin (r+1)) : Variable k r s := .inr (.inl (AxisRows.prefixVariable i))
def colPrefix {k r s : Nat} (i : Fin (s+1)) : Variable k r s := .inr (.inr (AxisRows.prefixVariable i))

def rowCheck {k r s : Nat} (i : Fin (r+2)) (port : Fin k) : Formula (Variable k r s) :=
  if h : i.val<r+1 then [[⟨.inl port,false⟩,⟨rowPrefix ⟨i.val,h⟩,true⟩]] else []

def colCheck {k r s : Nat} (c : Cell r s) (port : Fin k) : Formula (Variable k r s) :=
  if h : c.2.val<s+1 then
    [[⟨rowChoice c.1,false⟩,⟨.inl port,false⟩,⟨colPrefix ⟨c.2.val,h⟩,true⟩]]
  else []

def cellRows {k r s : Nat} (first : Bool) (port : Option (Fin k)) (c : Cell r s) : Formula (Variable k r s) :=
  match port with
  | none => [[⟨rowChoice c.1,false⟩,⟨colChoice c.2,false⟩]]
  | some p => [[⟨rowChoice c.1,false⟩,⟨colChoice c.2,false⟩,⟨.inl p,true⟩]] ++
     if first then rowCheck c.1 p ++ colCheck c p else []

def active {k r s : Nat} (a : Variable k r s → Bool) (port : Option (Fin k)) : Prop :=
  ∃ p, port=some p ∧ a (.inl p)=true

def interpreted {k r s : Nat} (a : Variable k r s → Bool) (c : Cell r s) : Prop :=
  (∀ i,a (rowChoice i)=true ↔ i=c.1) ∧ (∀ j,a (colChoice j)=true ↔ j=c.2) ∧
  (∀ i,a (rowPrefix i)=true ↔ c.1.val≤i.val) ∧ (∀ j,a (colPrefix j)=true ↔ c.2.val≤j.val)

theorem accepts_cell {k r s : Nat} (a : Variable k r s → Bool) (selected c : Cell r s)
    (known : interpreted a selected) (first : Bool) (port : Option (Fin k)) :
    evaluate .cnf (cellRows first port c) a=true ↔
      (selected=c → active a port) ∧
        (first=true → active a port → selected.1≤c.1 ∧ (selected.1=c.1 → selected.2≤c.2)) := by
  have mandatory (v : Bool) :
      (!(a (rowChoice c.1)) || !(a (colChoice c.2)) || v)=true ↔ (selected=c → v=true) := by
    simp only [Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,known.1,known.2.1]
    rcases selected with ⟨i,j⟩
    rcases c with ⟨x,y⟩
    simp only [Prod.mk.injEq]
    by_cases same : i=x <;> by_cases other : j=y <;> simp [same,other,eq_comm]
  cases port with
  | none =>
    simpa [cellRows,evaluate,rowTruth,Signed.eval,active] using mandatory false
  | some p =>
    have row : evaluate .cnf (rowCheck (s:=s) c.1 p) a=true ↔
        (a (.inl p)=true → selected.1≤c.1) := by
      unfold rowCheck
      split
      · simp only [evaluate,rowTruth,Signed.eval,List.all_cons,List.all_nil,List.map_cons,List.map_nil,
          List.any_cons,List.any_nil,id_eq,Bool.and_true,Bool.or_false,ite_true,ite_false,Bool.or_eq_true,known.2.2.1]
        cases a (.inl p) <;> simp <;> rfl
      · have bound := selected.1.isLt
        have good : selected.1≤c.1 := by change selected.1.val≤c.1.val; omega
        simp [evaluate,good]
    have col : evaluate .cnf (colCheck c p) a=true ↔
        (a (.inl p)=true → selected.1=c.1 → selected.2≤c.2) := by
      unfold colCheck
      split
      · simp only [evaluate,rowTruth,Signed.eval,List.all_cons,List.all_nil,List.map_cons,List.map_nil,
          List.any_cons,List.any_nil,id_eq,Bool.and_true,Bool.or_false,ite_true,ite_false,Bool.or_eq_true,known.2.2.2]
        have equal : a (rowChoice c.1)=true ↔ selected.1=c.1 := known.1 c.1 |>.trans eq_comm
        rw [← equal]
        cases a (.inl p) <;> cases a (rowChoice c.1) <;> simp <;> rfl
      · have bound := selected.2.isLt
        have good : selected.2≤c.2 := by change selected.2.val≤c.2.val; omega
        simp [evaluate,good]
    have main : evaluate .cnf ([[⟨rowChoice c.1,false⟩,⟨colChoice c.2,false⟩,⟨.inl p,true⟩]] :
        Formula (Variable k r s)) a=true ↔ (selected=c → a (.inl p)=true) := by
      simpa [evaluate,rowTruth,Signed.eval,Bool.or_assoc] using mandatory (a (.inl p))
    have isActive : active a (some p) ↔ a (.inl p)=true := by
      constructor
      · rintro ⟨q,h,hit⟩
        injection h with same
        exact same ▸ hit
      · exact fun hit => ⟨p,rfl,hit⟩
    cases first
    · simpa only [cellRows,Bool.false_eq_true,ite_false,List.append_nil,isActive,false_implies,true_and,and_true] using main
    · simp only [cellRows,ite_true,AxisRows.evaluate_append,Bool.and_eq_true,main,row,col,isActive,true_implies]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨rGood,cGood⟩ hit
        exact ⟨rGood hit,cGood hit⟩
      · intro good
        exact ⟨fun hit => (good hit).1,fun hit => (good hit).2⟩

def axisRows (k r s : Nat) : Formula (Variable k r s) :=
  substitute (fun v => ⟨.inr (.inl v),true⟩) (AxisRows.allocated r) ++
    substitute (fun v => ⟨.inr (.inr v),true⟩) (AxisRows.allocated s)

def cells (r s : Nat) : List (Cell r s) :=
  (List.finRange (r+2)).flatMap (fun row => (List.finRange (s+2)).map (fun col => (row,col)))

theorem all_cells {r s : Nat} (c : Cell r s) : c∈cells r s := by
  exact List.mem_flatMap.mpr ⟨c.1,List.mem_finRange _,List.mem_map.mpr ⟨c.2,List.mem_finRange _,rfl⟩⟩

def portIndex (k : Nat) {r s : Nat} (c : Cell r s) : Option (Fin k) :=
  if h : GridSelection.cellCode c<k then some ⟨GridSelection.cellCode c,h⟩ else none

def selectionRows (k r s : Nat) (first : Bool) : Formula (Variable k r s) :=
  (cells r s).flatMap fun c => cellRows first (portIndex k c) c

def rows (k r s : Nat) (first : Bool) : Formula (Variable k r s) :=
  axisRows k r s ++ selectionRows k r s first

theorem selection_spec {k r s : Nat} (a : Variable k r s → Bool) (selected : Cell r s)
    (known : interpreted a selected) (first : Bool) :
    evaluate .cnf (selectionRows k r s first) a=true ↔
      active a (portIndex k selected) ∧
        (first=true → ∀ other : Cell r s, active a (portIndex k other) →
          GridSelection.cellCode selected≤GridSelection.cellCode other) := by
  have checks : evaluate .cnf (selectionRows k r s first) a=true ↔
      ∀ c : Cell r s,evaluate .cnf (cellRows first (portIndex k c) c) a=true := by
    simp only [selectionRows,evaluate,List.all_flatMap,List.all_eq_true]
    exact ⟨fun h c => h c (all_cells c),fun h c _ => h c⟩
  rw [checks]
  constructor
  · intro h
    exact ⟨((accepts_cell a selected selected known first _).mp (h selected)).1 rfl,
      fun exact other hit => (GridSelection.code_compare selected other).mpr
        (((accepts_cell a selected other known first _).mp (h other)).2 exact hit)⟩
  · rintro ⟨hit,firstCell⟩ c
    exact (accepts_cell a selected c known first _).mpr
      ⟨fun equal => equal ▸ hit,fun counted hot => (GridSelection.code_compare selected c).mp
        (firstCell counted c hot)⟩

theorem axes_spec {k r s : Nat} (a : Variable k r s → Bool) :
    evaluate .cnf (axisRows k r s) a=true ↔
      evaluate .cnf (AxisRows.allocated r) (fun v => a (.inr (.inl v)))=true ∧
      evaluate .cnf (AxisRows.allocated s) (fun v => a (.inr (.inr v)))=true := by
  simp only [axisRows,AxisRows.evaluate_append,Bool.and_eq_true,evaluate_substitute,pullback,Signed.eval,ite_true]
  rfl

def rowWeight {k r s : Nat} (c : Cell r s) : Option (Fin k) → Nat
  | none => 0
  | some _ => if c.1.val<r+1 then 1 else 0

def colWeight {k r s : Nat} (c : Cell r s) : Option (Fin k) → Nat
  | none => 0
  | some _ => if c.2.val<s+1 then 1 else 0

def presentCells (k r s : Nat) : Nat :=
  ((cells r s).map fun c => if (portIndex k c).isSome then 1 else 0).sum

def rowChecks (k r s : Nat) : Nat := ((cells r s).map fun c => rowWeight c (portIndex k c)).sum
def colChecks (k r s : Nat) : Nat := ((cells r s).map fun c => colWeight c (portIndex k c)).sum

theorem cell_cost {k r s : Nat} (first : Bool) (port : Option (Fin k)) (c : Cell r s) :
    (cellRows first port c).length=1+(if first then rowWeight c port+colWeight c port else 0) ∧
    ClauseCosts.cost id (cellRows first port c)=2+(if port.isSome then 1 else 0)+
      (if first then 2*rowWeight c port+3*colWeight c port else 0) ∧
    ClauseCosts.width (cellRows first port c)≤3 := by
  cases port with
  | none => cases first <;> simp [cellRows,rowWeight,colWeight,ClauseCosts.cost,ClauseCosts.width]
  | some p =>
    cases first
    · simp [cellRows,ClauseCosts.cost,ClauseCosts.width]
    · by_cases h : c.1.val<r+1 <;> by_cases j : c.2.val<s+1 <;>
        simp [cellRows,rowCheck,colCheck,rowWeight,colWeight,h,j,ClauseCosts.cost,ClauseCosts.width] <;> decide

theorem cells_length (r s : Nat) : (cells r s).length=(r+2)*(s+2) := by
  simp [cells,List.length_flatMap,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat]

private theorem selection_cost_for {k r s : Nat} (cs : List (Cell r s)) (first : Bool) :
    let result := cs.flatMap fun c => cellRows first (portIndex k c) c
    let present := (cs.map fun c => if (portIndex k c).isSome then 1 else 0).sum
    let row := (cs.map fun c => rowWeight c (portIndex k c)).sum
    let col := (cs.map fun c => colWeight c (portIndex k c)).sum
    result.length=cs.length+(if first then row+col else 0) ∧
      ClauseCosts.cost id result=2*cs.length+present+(if first then 2*row+3*col else 0) ∧
      ClauseCosts.width result≤3 := by
  induction cs with
  | nil => cases first <;> simp [ClauseCosts.cost,ClauseCosts.width]
  | cons c tail ih =>
    have cell := cell_cost first (portIndex k c) c
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,List.sum_cons,
      ClauseCosts.append,ClauseCosts.width_append,Nat.max_le] at ih ⊢
    refine ⟨?_,?_,⟨cell.2.2,ih.2.2⟩⟩
    · have h := cell.1
      have t := ih.1
      cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h t ⊢ <;> omega
    · have h := cell.2.1
      have t := ih.2.1
      cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h t ⊢ <;> omega

theorem selection_cost (k r s : Nat) (first : Bool) :
    let area := (r+2)*(s+2)
    let row := rowChecks k r s
    let col := colChecks k r s
    (selectionRows k r s first).length=area+(if first then row+col else 0) ∧
      ClauseCosts.cost id (selectionRows k r s first)=2*area+presentCells k r s+
        (if first then 2*row+3*col else 0) ∧
      ClauseCosts.width (selectionRows k r s first)≤3 := by
  simpa only [selectionRows,rowChecks,colChecks,presentCells,cells_length] using
    (selection_cost_for (k:=k) (cells r s) first)

theorem costs (k r s : Nat) (first : Bool) :
    let area := (r+2)*(s+2)
    let row := rowChecks k r s
    let col := colChecks k r s
    (rows k r s first).length=4*(r+s)+4+area+(if first then row+col else 0) ∧
      ClauseCosts.cost id (rows k r s first)=9*(r+s)+8+2*area+presentCells k r s+
        (if first then 2*row+3*col else 0) ∧ ClauseCosts.width (rows k r s first)≤3 := by
  have selection := selection_cost k r s first
  have rowAxis := AxisRows.allocated_cost r
  have colAxis := AxisRows.allocated_cost s
  simp only [rows,axisRows,List.length_append,substitution_sizes,ClauseCosts.append,ClauseCosts.substitute,
    ClauseCosts.width_append,ClauseCosts.width_substitute,Nat.max_le]
  exact ⟨by omega,by omega,⟨⟨rowAxis.2.2,colAxis.2.2⟩,selection.2.2⟩⟩

end NPFormal.GridRows
