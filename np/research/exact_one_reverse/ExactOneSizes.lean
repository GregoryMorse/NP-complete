import ExactOneEmission

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactOneSizes
open TripleBridge ExactOneTape ExactOneEmission
open NaeTape (Raw gateInputs residual)

def gates (compact : Bool) (cs : List (List Raw)) : Nat := NaeTape.auxiliaries compact cs
def nonunit {A : Type} (cs : List (List A)) : Nat := (cs.filter (fun c => decide (2 ≤ c.length))).length

private theorem terminalExtra_eq (compact : Bool) (c : List Raw) :
    terminalExtra compact (residual compact c.tail) =
      if compact && decide (2 ≤ c.length) then 1 else 0 := by
  cases compact
  · simp [terminalExtra]
  · cases c with
    | nil => simp [terminalExtra,residual]
    | cons h xs =>
      cases xs with
      | nil => simp [terminalExtra,residual]
      | cons x tail =>
        have present : (x::tail).getLast?.isSome = true := by
          cases h' : (x::tail).getLast? with
          | none => have eq := List.getLast?_eq_none_iff.mp h'; contradiction
          | some l => rfl
        simp [terminalExtra,residual,present]

theorem auxiliaries_eq (compact : Bool) (cs : List (List Raw)) :
    auxiliaries compact cs = 4*gates compact cs + if compact then nonunit cs else 0 := by
  induction cs with
  | nil => cases compact <;> rfl
  | cons c cs ih =>
    change extra compact c + auxiliaries compact cs =
      4*((gateInputs compact c.tail).length+gates compact cs) +
        if compact then nonunit (c::cs) else 0
    rw [ih]
    unfold extra
    rw [terminalExtra_eq]
    cases compact
    · simp [Nat.mul_add,Nat.add_assoc]
    · by_cases width : 2 ≤ c.length <;>
        simp [nonunit,width,Nat.mul_add] <;> omega

private theorem chain_size (compact : Bool) (ref start : Nat) (head : Raw) (last : Option Raw) (xs : List Raw) :
    (chain compact ref start head last xs).length = 1 + 3*xs.length := by
  induction xs generalizing start head with
  | nil => rfl
  | cons b tail ih => simp [chain,gate,ih]; omega

theorem tape_size (compact : Bool) (ref start : Nat) (cs : List (List Raw)) :
    (tape compact ref start cs).length = cs.length + 3*gates compact cs := by
  have size (a : Nat) (c : List Raw) : (clause compact ref a c).length =
      1 + 3*(gateInputs compact c.tail).length := by
    cases c with
    | nil => simp [clause,gateInputs]
    | cons a xs => exact chain_size _ _ _ _ _ _
  induction cs generalizing start with
  | nil => simp [tape,gates,NaeTape.auxiliaries]
  | cons c cs ih =>
    simp only [tape,List.length_append,size,ih,gates,NaeTape.auxiliaries,NaeTape.extra,List.length_cons,
      List.map_cons,List.sum_cons,Nat.mul_add]
    omega

def sourceGates (compact : Bool) (f : CNF) : Nat :=
  (f.clauses.map (fun c => c.length - (if compact then 2 else 1))).sum

theorem gate_statistic (compact : Bool) (f : CNF) : gates compact (PalomarBridge.formula f) = sourceGates compact f := by
  unfold gates NaeTape.auxiliaries sourceGates PalomarBridge.formula
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  simp [Function.comp_def,NaeTape.extra_formula]

private theorem nonunit_statistic (f : CNF) :
    nonunit (PalomarBridge.formula f) = nonunit f.clauses := by
  unfold nonunit PalomarBridge.formula
  rw [List.filter_map,List.length_map]
  simp [Function.comp_def]

def headerCount (compact : Bool) (f : CNF) : Nat := if anchored compact f then 1 else 0

def parameters (p : Input) : Nat × Nat × Nat := (p.n,p.tape.length,3*p.tape.length)

private theorem header_sizes (compact : Bool) (f : CNF) :
    (anchorBits compact f).length = 2*headerCount compact f ∧ (header compact f).length = headerCount compact f := by
  cases h : anchored compact f <;> simp [h,anchorBits,header,headerCount]

theorem output_parameters (compact : Bool) (f : CNF) :
    parameters (output compact f) =
      if bad f then (1,1,3)
      else
        (f.n + 2*headerCount compact f + 4*sourceGates compact f +
            (if compact then nonunit f.clauses else 0),
          headerCount compact f + f.clauses.length + 3*sourceGates compact f,
          3*(headerCount compact f + f.clauses.length + 3*sourceGates compact f)) := by
  cases h : bad f
  · have out : output compact f = live compact f h := by simp [output,h]
    rw [out]
    have hs := header_sizes compact f
    simp only [parameters,ExactOneEmission.live,NaeEmission.pack,List.length_pmap,List.length_append,dimension,start,
      tape_size,auxiliaries_eq,hs.1,hs.2,h,gate_statistic,nonunit_statistic,Bool.false_eq_true,ite_false]
    simp [PalomarBridge.formula,Nat.add_assoc]
  · have guard : ¬bad f = false := by simp [h]
    rw [show output compact f = failed by simp [output,guard]]
    simp [h,parameters,failed,NaeEmission.failed]

private theorem gate_savings {A : Type} (cs : List (List A)) :
    (cs.map (fun c => c.length-1)).sum = (cs.map (fun c => c.length-2)).sum + nonunit cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h : c.length-1 = c.length-2 + if 2 ≤ c.length then 1 else 0 := by
      split <;> omega
    simp only [List.map_cons,List.sum_cons,ih]
    by_cases w : 2 ≤ c.length <;> simp [nonunit,w] <;> omega

theorem compact_saves (f : CNF) (live : bad f = false) :
    let a := parameters (output false f)
    let b := parameters (output true f)
    a.1 = b.1 + 2*headerCount false f + 3*nonunit f.clauses ∧
      a.2.1 = b.2.1 + headerCount false f + 3*nonunit f.clauses := by
  have hg : sourceGates false f = sourceGates true f + nonunit f.clauses := gate_savings _
  have hc : headerCount true f = 0 := by simp [headerCount,anchored]
  simp only [output_parameters,live,Bool.false_eq_true,ite_false,ite_true,hc,hg]
  omega

end NPFormal.ExactOneSizes
