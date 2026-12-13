import ShiftCompiler
import PaletteAnchors
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace ColorPath
open NPFormal
open PaletteOR (Color bit)

open PaletteLayout
open PaletteSizes (gates liveAnchors)
open PaletteTape (Tape lookup)
open PaletteAnchors (uses irrelevance new_irrelevance)

variable {n : Nat}

theorem path_size (r : Run n) (ls : List (Literal n)) :
    let q := (path r ls).tape.plan
    q.dim=r.tape.plan.dim+2*ls.length ∧ q.edges.length=r.tape.plan.edges.length+5*ls.length := by
  induction ls generalizing r with
  | nil => simp [path]
  | cons l ls ih =>
    have step : (next r l).tape.plan.dim=r.tape.plan.dim+2 ∧
        (next r l).tape.plan.edges.length=r.tape.plan.edges.length+5 := by
      simp [next,PaletteLayout.append,edges]
    have h := ih (next r l)
    dsimp only [path]
    rw [h.2,h.1,step.2,step.1,List.length_cons]
    omega

theorem finish_size (t : Tape n) (r : List (Literal n)) (live : r≠[]) :
    (finish t r).plan.dim=t.plan.dim+2*(r.length-1) ∧
    (finish t r).plan.edges.length=t.plan.edges.length+5*(r.length-1)+1 := by
  cases r with
  | nil => contradiction
  | cons l ls =>
    have h := path_size (startRun t) ls
    simp only [finish,close,PaletteLayout.restrict,List.length_append,List.length_cons,List.length_nil,
      Nat.add_sub_cancel]
    exact ⟨h.1,congrArg (· + 1) h.2⟩

theorem emit_size (t : Tape n) (rs : List (List (Literal n))) (live : []∉rs) :
    (emit t rs).plan.dim=t.plan.dim+2*gates rs ∧
    (emit t rs).plan.edges.length=t.plan.edges.length+5*gates rs+rs.length := by
  induction rs generalizing t with
  | nil => simp [emit,gates]
  | cons r rs ih =>
    have first := finish_size t r (fun eq => live (eq ▸ List.mem_cons_self))
    have later := ih (finish t r) (fun h => live (List.mem_cons_of_mem _ h))
    have split : gates (r::rs)=r.length-1+gates rs := rfl
    rw [emit,later.2,later.1,first.2,first.1,split,List.length_cons]
    omega

theorem gate_count (p : CNF) : gates (inputTape p).clauses=gates p.clauses := by
  have eq (r : List (Literal p.n)) : (flipHead r).length=r.length := by cases r <;> rfl
  simp [inputTape,recode,ports,gates,List.map_map,Function.comp_def,eq]

theorem plan_size (p : CNF) (live : []∉p.clauses) :
    (plan p).dim=3+p.n+(mixed (ports p)).length+2*gates p.clauses ∧
    (plan p).edges.length=p.n+2*(mixed (ports p)).length+5*gates p.clauses+p.clauses.length := by
  have h := emit_size (PaletteTape.base (inputTape p)) _ (noEmpty p live)
  have root := PaletteSizes.bank_size (PaletteTape.initial p.n) (PaletteTape.negativeIndices (inputTape p))
  rw [gate_count] at h
  have size : (inputTape p).clauses.length=p.clauses.length := by simp [inputTape,recode,ports]
  have count : PaletteTape.negativeIndices (inputTape p)=mixed (ports p) := attained _
  change (plan p).dim=_ ∧ (plan p).edges.length=_ at h
  rw [size] at h
  unfold PaletteTape.base at h
  rw [root.2,root.1,count] at h
  simpa [PaletteTape.initial,start,initialEdges] using h

theorem next_use (r : Run n) (l : Literal n) (c : Color) :
    uses (next r l).tape.plan.edges c=
      (uses r.tape.plan.edges c || ((r.coord.val==c.val) || (c==0))) := by
  change @uses (r.tape.plan.dim+2) (r.tape.plan.edges.map Edge.keep++edges r l) c=_
  rw [PaletteAnchors.append_use r.tape.plan]
  have old := irrelevance (lookup r.tape l).coord (lookup r.tape l).beyond c
  have fresh := new_irrelevance r.tape.plan (0 : Fin 2) c
  have fresh' := new_irrelevance r.tape.plan (1 : Fin 2) c
  simp only [uses,edges,List.any_cons,List.any_nil,Bool.or_false,Bool.false_or,across,inside,
    Fin.val_castAdd,old,fresh,fresh',anchor,Fin.val_castLE]
  congr 2
  exact BEq.comm

theorem path_use (r : Run n) (ls : List (Literal n)) (c : Color) :
    uses (path r ls).tape.plan.edges c=
      (uses r.tape.plan.edges c || (!ls.isEmpty && ((r.coord.val==c.val) || (c==0)))) ∧
    ((path r ls).coord.val==c.val)=(ls.isEmpty && (r.coord.val==c.val)) := by
  induction ls generalizing r with
  | nil => simp [path]
  | cons l ls ih =>
    have fresh : ((next r l).coord.val==c.val)=false := new_irrelevance r.tape.plan (1 : Fin 2) c
    rw [path,(ih _).1,(ih _).2,next_use,fresh]
    cases c==0 <;> simp [Bool.or_assoc]

theorem finish_use (t : Tape n) (r : List (Literal n)) (c : Color) (live : r≠[]) :
    uses (finish t r).plan.edges c=(uses t.plan.edges c || (c==1) || (decide (0<r.length-1) && (c==0))) := by
  cases r with
  | nil => contradiction
  | cons l ls =>
    let q := path (startRun t) ls
    have old := irrelevance (lookup q.tape l).coord (lookup q.tape l).beyond c
    have endpoint : uses [lastEdge q l] c=(q.coord.val==c.val) := by
      unfold lastEdge PaletteTrim.orient
      split <;> simp [uses,old]
    change uses (q.tape.plan.edges++[lastEdge q l]) c=_
    rw [show uses (q.tape.plan.edges++[lastEdge q l]) c=
      (uses q.tape.plan.edges c || uses [lastEdge q l] c) from List.any_append,endpoint]
    rw [(path_use (startRun t) ls c).1,(path_use (startRun t) ls c).2]
    have test : ((startRun t).coord.val==c.val)=(c==1) := BEq.comm
    rw [test]
    cases ls <;> simp [startRun,Bool.or_assoc]

theorem emit_use (t : Tape n) (rs : List (List (Literal n))) (c : Color) (live : []∉rs) :
    uses (emit t rs).plan.edges c=(uses t.plan.edges c || (!rs.isEmpty && (c==1)) ||
      (decide (0<gates rs) && (c==0))) := by
  induction rs generalizing t with
  | nil => simp [emit,gates]
  | cons r rs ih =>
    have head : r≠[] := by intro eq; exact live (eq ▸ List.mem_cons_self)
    have tail : []∉rs := fun h => live (List.mem_cons_of_mem _ h)
    have split : gates (r::rs)=r.length-1+gates rs := rfl
    have nonzero (a b : Nat) : decide (0<a+b)=(decide (0<a) || decide (0<b)) := by
      by_cases h : 0<a
      · simp [h,show 0<a+b by omega]
      · simp [show a=0 by omega]
    rw [emit,ih _ tail,finish_use _ _ _ head,split,nonzero]
    cases c==1 <;> cases c==0 <;> simp [Bool.or_assoc]

theorem plan_use (p : CNF) (live : []∉p.clauses) (c : Color) :
    uses (plan p).edges c=((decide (0<p.n) && (c==2)) || (!p.clauses.isEmpty && (c==1)) ||
      (decide (0<gates p.clauses) && (c==0))) := by
  have empty : (inputTape p).clauses.isEmpty=p.clauses.isEmpty := by simp [inputTape,recode,ports]
  unfold plan
  rw [emit_use _ _ _ (noEmpty p live),PaletteAnchors.base_use,empty,gate_count]

def pinCount (p : CNF) := (if 0<gates p.clauses then 1 else 0)+
  (if p.clauses.isEmpty then 0 else 1)+(if 0<p.n then 1 else 0)

theorem retained {d : Nat} (pins : 3≤d) (es : List (PaletteLayout.Edge d))
    (p : CNF) (live : []∉p.clauses)
    (same : ∀ c, uses es c=uses (plan p).edges c) : (liveAnchors pins es).length=pinCount p := by
  have test (c : Fin 3) : PaletteTrim.retained es (anchor pins c)=uses es c := by
    have lt := c.isLt
    have small : ¬3≤(anchor pins c).val := Nat.not_le.mpr lt
    unfold PaletteTrim.retained uses
    rw [decide_eq_false small,Bool.false_or]
    apply congrArg es.any
    funext e
    change (c.val==e.lo.val || c.val==e.hi.val)=(e.lo.val==c.val || e.hi.val==c.val)
    rw [show (c.val==e.lo.val)=(e.lo.val==c.val) from BEq.comm,
        show (c.val==e.hi.val)=(e.hi.val==c.val) from BEq.comm]
  rw [liveAnchors,show List.finRange 3=[0,1,2] by decide]
  simp only [test,same,plan_use p live,pinCount]
  cases p.clauses.isEmpty <;> by_cases g : 0<gates p.clauses <;> by_cases h : 0<p.n <;> simp [g,h]

def order (p : CNF) := p.n+(mixed (ports p)).length+2*gates p.clauses+pinCount p

theorem orders (p : CNF) (live : []∉p.clauses) :
    (pre.map p).graph.n=order p ∧ (strict.map p).graph.n=order p+1 := by
  have h := (plan_size p live).1
  let q : PalettePermutations.Frame := ⟨(plan p).dim,(plan p).pins,(plan p).edges⟩
  have keep (c : Color) : uses (free q).body c=uses (plan p).edges c := by
    simp [q,free,uses,List.any_map,Edge.keep,Function.comp_def]
  simp only [pre,strict,run,runStrict,dite_eq_right live]
  change (PaletteTrim.output (plan p).edges).graph.n=_ ∧ (PaletteTrim.output (free q).body).graph.n=_
  rw [PaletteSizes.trim_order (plan p).pins,PaletteSizes.trim_order (free q).pins,
    retained _ _ p live (fun _ => rfl),retained _ _ p live keep]
  change (plan p).dim-3+pinCount p=_ ∧ (plan p).dim+1-3+pinCount p=_
  unfold order
  omega

end ColorPath
