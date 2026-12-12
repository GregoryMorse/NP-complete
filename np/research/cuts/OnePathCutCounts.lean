import HardPathCuts
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OnePathCutCounts
open HardPathCuts

def completions : (negative : Bool) → List (Bool × inside negative)
  | false => [(false,false),(false,true),(true,false),(true,true)]
  | true => [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
             (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem complete (negative c : Bool) (x : inside negative) : (c,x)∈completions negative := by
  cases negative
  · cases c <;> cases x <;> decide
  · obtain ⟨x,y⟩ := x
    cases c <;> cases x <;> cases y <;> decide

theorem duplicate_free (negative : Bool) : (completions negative).Nodup := by
  cases negative <;> decide

def tally (negative a b : Bool) : Nat :=
  ((completions negative).filter fun (c,x) =>
    decide (bundleScore negative a b c (fun _ : Fin 1 => x)=ideal (p:=1) negative a b)).length

theorem one_path_cap (negative a b c : Bool) (x : inside negative) :
    bundleScore negative a b c (fun _ : Fin 1 => x)≤ideal (p:=1) negative a b := by
  cases negative
  · cases a <;> cases b <;> cases c <;> cases x <;> decide
  · obtain ⟨x,y⟩ := x
    cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> decide

theorem canonical_attains (negative a b : Bool) :
    bundleScore negative a b (phase negative b) (fun _ : Fin 1 => canonical b negative)=ideal (p:=1) negative a b := by
  cases negative <;> cases a <;> cases b <;> decide

theorem zero_paths_can_exceed (negative : Bool) :
    ∃ (a b c : Bool),ideal (p:=0) negative a b<bundleScore negative a b c (fun i : Fin 0 => i.elim0) := by
  cases negative
  · exact ⟨false,false,true,by decide⟩
  · exact ⟨false,true,true,by decide⟩

theorem fiber_size (negative a b : Bool) :
    tally negative a b=if a=phase negative b then (if negative then 4 else 3) else 1 := by
  cases negative <;> cases a <;> cases b <;> decide

theorem no_uniform_divisor (negative : Bool) : ¬∃ d : Nat,∀ a b,tally negative a b=d := by
  rintro ⟨d,each⟩
  have low := each true (phase negative false)
  have high := each false (phase negative false)
  cases negative <;> rw [fiber_size] at low high <;> simp [phase] at low high <;> omega

end NPFormal.OnePathCutCounts
