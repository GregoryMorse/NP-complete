import SatPorts
import PortArcCounts
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatPortSizes
open PortGraph PortNumbering PortTape PortGraphs SatPortClauses

def literals (f : CNF) : Nat := (f.clauses.map List.length).sum

private theorem all_slots_length {r : Nat} (width : Fin r → Nat) (rows : List (Fin r)) :
    (rows.flatMap (slotsForRow width)).length=(rows.map width).sum := by
  induction rows with
  | nil => rfl
  | cons j rest ih =>
    simp only [List.flatMap_cons,List.length_append,slotsForRow,List.length_map,List.length_finRange,
      List.map_cons,List.sum_cons]
    rw [← ih]

theorem occurrence_count (f : CNF) : (PortTape.occurrences f).length=literals f := by
  change ((List.finRange f.clauses.length).flatMap (slotsForRow (fun i => (f.clauses.get i).length))).length=_
  rw [all_slots_length]
  have mapRows : (List.finRange f.clauses.length).map (fun i => (f.clauses.get i).length)=f.clauses.map List.length := by
    rw [List.finRange,List.map_ofFn]
    have all : (List.ofFn (fun i : Fin f.clauses.length => f.clauses.get i))=f.clauses := List.ofFn_getElem
    have image := congrArg (List.map List.length) all
    rw [List.map_ofFn] at image
    exact image
  rw [mapRows]
  rfl

theorem widths_sum (f : CNF) (order : RowOrder f) : (widths f order).sum=literals f := by
  let ws := widths f order
  let orderSlots := (List.finRange ws.length).flatMap (slotsForRow (Width ws))
  let read := orderSlots.map (readSlot f order)
  have listSlots (p : Slot f order) : p ∈ orderSlots := List.mem_flatMap.mpr
    ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,by cases p; rfl⟩⟩
  have readNodup : read.Nodup := (slots_nodup _ _ (List.nodup_finRange _)).map _
    (fun _ _ absent same => absent (readSlot_injective f order same))
  have rawNodup : (PortTape.occurrences f).Nodup := slots_nodup _ _ (List.nodup_finRange _)
  have readAll (x : Occurrence f) : x ∈ read := by
    obtain ⟨p,seen⟩ := readSlot_surjective f order x
    exact List.mem_map.mpr ⟨p,listSlots p,seen⟩
  have bound := readNodup.length_le_of_subset (l₂:=PortTape.occurrences f) (fun x _ => listed f x)
  have reverse := rawNodup.length_le_of_subset (l₂:=read) (fun x _ => readAll x)
  have result := (Nat.le_antisymm bound reverse).trans (occurrence_count f)
  have mapWidths : (List.finRange ws.length).map (Width ws)=ws := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  change (orderSlots.map (readSlot f order)).length=literals f at result
  rw [List.length_map] at result
  have sum := all_slots_length (Width ws) (List.finRange ws.length)
  rw [mapWidths] at sum
  exact sum.symm.trans result

theorem raw_sizes (f : CNF) (order : RowOrder f) (live : 0<f.n) (mandatory : Bool) :
    (directedGraph f order mandatory live).n=3*f.n+3*literals f+f.clauses.length+1 ∧
      (emitNumbered (liveWidths f order live) (PortTape.tape f order) mandatory).length=
        6*f.n+(if mandatory then 7 else 8)*literals f+1 := by
  have size := emitNumbered_size (liveWidths f order live) (PortTape.tape f order) mandatory
  rw [widths_length,widths_sum] at size
  exact size

def gates (f : CNF) : Nat := (f.clauses.map (fun row => row.length-1)).sum
def pins (f : CNF) : Nat := if f.clauses.isEmpty then 0 else 1

theorem gates_length (f : CNF) (ok : ExactOneEmission.bad f=false) :
    gates f + f.clauses.length=literals f := by
  have aux {n : Nat} (cs : List (List (Literal n))) (h : ∀ c∈cs,c≠[]) :
      (cs.map (fun row => row.length-1)).sum+cs.length=(cs.map List.length).sum := by
    induction cs with
    | nil => rfl
    | cons c tail ih =>
      have size := List.length_pos_iff.mpr (h c (List.mem_cons_self ..))
      have rest := ih (fun row mem => h row (List.mem_cons_of_mem _ mem))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  exact aux f.clauses (fun c found => List.isEmpty_eq_false_iff.mp
    (Bool.eq_false_iff.mpr (List.any_eq_false.mp ok c found)))

private theorem plain_gate_length (reference start : Nat) (a : NaeTape.Raw) (xs : List NaeTape.Raw) :
    (ExactOneTape.chain false reference start a none xs).length=3*xs.length+1 := by
  induction xs generalizing start a with
  | nil => rfl
  | cons b tail ih =>
    simp only [ExactOneTape.chain,List.length_append,ih,ExactOneTape.gate,List.length_cons,List.length_nil]
    omega

private theorem plain_tape_length (reference start : Nat) (cs : List (List NaeTape.Raw)) :
    (ExactOneTape.tape false reference start cs).length =
      cs.length+3*((cs.map (fun row => row.length-1)).sum) := by
  induction cs generalizing start with
  | nil => rfl
  | cons c rest ih =>
    have count : (ExactOneTape.clause false reference start c).length=3*(c.length-1)+1 := by
      cases c with
      | nil => rfl
      | cons a xs =>
        simp only [ExactOneTape.clause,NaeTape.residual,NaeTape.gateInputs,Bool.false_eq_true,ite_false,
          List.length_cons,Nat.add_sub_cancel]
        exact plain_gate_length reference start a xs
    simp only [ExactOneTape.tape,List.length_append,count,ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem raw_lengths (f : CNF) :
    (PalomarBridge.formula f).map List.length=f.clauses.map List.length ∧
      ((PalomarBridge.formula f).map (fun row => row.length-1)).sum=gates f := by
  simp [PalomarBridge.formula,gates,List.map_map,Function.comp_def]

theorem exactInput_sizes (f : CNF) (ok : ExactOneEmission.bad f=false) :
    (tripleInput f ok).n=f.n+2*pins f+4*gates f ∧
      (tripleInput f ok).clauses.length=f.clauses.length+pins f+3*gates f ∧
      literals (tripleInput f ok)=3*((tripleInput f ok).clauses.length) := by
  have aux : ExactOneTape.auxiliaries false (PalomarBridge.formula f)=4*gates f := by
    have generic : ∀ cs : List (List NaeTape.Raw),
        ExactOneTape.auxiliaries false cs=4*(cs.map (fun row => row.length-1)).sum := by
      intro rows
      induction rows with
      | nil => rfl
      | cons a rest ih =>
        change ExactOneTape.extra false a+ExactOneTape.auxiliaries false rest=_
        rw [ih]
        simp only [ExactOneTape.extra,NaeTape.gateInputs,NaeTape.residual,ExactOneTape.terminalExtra,
          Bool.false_eq_true,Bool.false_and,ite_false,List.length_tail,List.map_cons,List.sum_cons]
        omega
    rw [generic,(raw_lengths f).2]
  have count : (ExactOneTape.tape false f.n (ExactOneEmission.start false f) (PalomarBridge.formula f)).length=
      f.clauses.length+3*gates f := by
    rw [plain_tape_length,(raw_lengths f).2]
    simp [PalomarBridge.formula]
  have knobs : (ExactOneEmission.anchorBits false f).length=2*pins f ∧ (ExactOneEmission.header false f).length=pins f := by
    cases h : f.clauses.isEmpty <;>
      simp [ExactOneEmission.anchorBits,ExactOneEmission.header,ExactOneEmission.anchored,pins,h]
  refine ⟨?_,?_,?_⟩
  · change ExactOneEmission.dimension false f=_
    rw [ExactOneEmission.dimension,ExactOneEmission.start,knobs.1,aux]
  · simp only [tripleInput,ofTriples,ExactOneEmission.live,NaeEmission.pack,List.length_map,List.length_pmap,
      List.length_append,knobs.2,count]
    omega
  · let rows := (ExactOneEmission.live false f ok).tape
    change ((rows.map TripleBridge.Triple.literals).map List.length).sum=3*(rows.map TripleBridge.Triple.literals).length
    clear_value rows
    induction rows with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,TripleBridge.Triple.literals,List.length_cons,List.length_nil] at *
      omega

theorem live_exact_sizes (f : CNF) (ok : ExactOneEmission.bad f=false) (live : 0<f.n) :
    (directedGraph (tripleInput f ok) (rowOrder f ok) true (SatPorts.exactInput_live f ok live)).n=
      3*f.n+10*f.clauses.length+16*pins f+42*gates f+1 ∧
    (emitNumbered (liveWidths (tripleInput f ok) (rowOrder f ok) (SatPorts.exactInput_live f ok live))
      (PortTape.tape (tripleInput f ok) (rowOrder f ok)) true).length=
      6*f.n+21*f.clauses.length+33*pins f+87*gates f+1 := by
  have size := raw_sizes (tripleInput f ok) (rowOrder f ok) (SatPorts.exactInput_live f ok live) true
  have data := exactInput_sizes f ok
  have variables := data.1
  have clauses := data.2.1
  have slots := data.2.2
  constructor
  · have h := size.1
    omega
  · have h := size.2
    simp only [ite_true] at h
    omega

end NPFormal.SatPortSizes
