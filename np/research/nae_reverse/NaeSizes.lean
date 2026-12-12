import NaeWitnesses

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeSizes
open NaeEmission NaeTape

def slots (compact : Bool) (f : CNF) : Nat :=
  (f.clauses.map (fun c => c.length - (if compact then 2 else 1))).sum

theorem shifted_slots (compact : Bool) (f : CNF) :
    auxiliaries compact (shifted f) = slots compact f := by
  simp only [auxiliaries,shifted,PalomarBridge.formula,List.map_map,Function.comp_def,extra_formula,
    List.length_map,slots]

def emitted (p : TripleBridge.Input) := (p.n,p.tape.length)

theorem parameters (compact : Bool) (f : CNF) :
    emitted (output compact f) =
      if bad f then (1,1) else (f.n+1+slots compact f, f.clauses.length+3*slots compact f) := by
  cases h : bad f
  · have eq : output compact f = live compact f := by simp [output,h]
    rw [eq]
    change ((live compact f).n,(live compact f).tape.length) =
      (f.n+1+slots compact f, f.clauses.length+3*slots compact f)
    apply Prod.ext
    · change start f + auxiliaries compact (shifted f) = _
      rw [shifted_slots]
      rfl
    · calc
        _ = (tape compact (start f) (shifted f)).length :=
          @List.length_pmap _ _ (bounded (dimension compact f))
            (typedTriple (dimension compact f)) _ _
        _ = _ := by
          rw [tape_size,shifted_slots]
          simp [shifted,PalomarBridge.formula]
  · rw [show output compact f = failed by simp [output,h]]
    rfl

def nonunit (f : CNF) : Nat := (f.clauses.filter (fun c => 2 ≤ c.length)).length

private theorem saved {α : Type} (cs : List (List α)) :
    (cs.map (fun c => c.length-1)).sum =
      (cs.map (fun c => c.length-2)).sum + (cs.filter (fun c => 2 ≤ c.length)).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      by_cases h : 2 ≤ c.length
      · simp [h]; omega
      · simp [h]; omega

theorem terminal_saves (f : CNF) (live : bad f = false) :
    (output false f).n = (output true f).n + nonunit f ∧
      (output false f).tape.length = (output true f).tape.length + 3*nonunit f := by
  have compare : slots false f = slots true f + nonunit f := saved f.clauses
  have first := parameters false f
  have second := parameters true f
  simp only [live,Bool.false_eq_true,ite_false,emitted] at first second
  have a := congrArg Prod.fst first
  have b := congrArg Prod.snd first
  have c := congrArg Prod.fst second
  have d := congrArg Prod.snd second
  simp only [Prod.fst,Prod.snd] at a b c d
  constructor
  · rw [a,c,compare]
    omega
  · rw [b,d,compare,Nat.mul_add]
    omega

theorem raw_factor (compact : Bool) (f : CNF) : (NaeWitnesses.counted compact).factor f = 2 := rfl

end NPFormal.NaeSizes
