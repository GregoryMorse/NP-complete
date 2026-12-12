import PaletteSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PaletteAnchors
open PaletteLayout PaletteCells PaletteTape PaletteSizes

def uses {m : Nat} (edges : List (PaletteLayout.Edge m)) (c : Fin 3) : Bool :=
  edges.any (fun e => e.lo.val==c.val || e.hi.val==c.val)

theorem irrelevance {m : Nat} (x : Fin m) (after : 3≤x.val) (c : Fin 3) : (x.val==c.val)=false := by
  have lt := c.isLt
  exact beq_eq_false_iff_ne.mpr (by omega)

theorem new_irrelevance {n d : Nat} (p : Plan n) (x : Fin d) (c : Fin 3) :
    ((x.natAdd p.dim).val==c.val)=false := irrelevance _ (Nat.le_trans p.pins (Nat.le_add_right _ _)) c

theorem append_use {n d : Nat} (p : Plan n) (es : List (PaletteLayout.Edge (p.dim+d))) (c : Fin 3) :
    uses (p.edges.map Edge.keep++es) c=(uses p.edges c || uses es c) := by
  simp [uses,List.any_append,List.any_map,Function.comp_def,Edge.keep]

theorem neg_use {n : Nat} (p : Plan n) (a : Port p) (c : Fin 3) :
    uses (pushNeg p a).edges c=(uses p.edges c || (c==2)) := by
  change @uses (p.dim+1) (p.edges.map Edge.keep++negEdges p a) c=_
  rw [append_use p]
  have old : ((a.coord.castAdd 1).val==c.val)=false := irrelevance a.coord a.beyond c
  have new := new_irrelevance p (0 : Fin 1) c
  simp only [uses,negEdges,List.any_cons,List.any_nil,Bool.or_false,across,old,new]
  change (uses p.edges c || ((2 : Nat)==c.val))=(uses p.edges c || (c.val==2))
  rw [show (((2 : Nat)==c.val))=(c.val==2) from BEq.comm]

theorem or_use {n : Nat} (p : Plan n) (a b : Port p) (c : Fin 3) : uses (pushOr p a b).edges c=true := by
  change @uses (p.dim+4) (p.edges.map Edge.keep++orEdges p a b) c=true
  rw [append_use p]
  have rails : uses (orEdges p a b) c=true := by
    have all : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide
    rcases all c with rfl|rfl|rfl <;> simp [uses,orEdges,across,anchor]
  rw [rails,Bool.or_true]

theorem terminal_use {n : Nat} (p : Plan n) (a : Port p) (c : Fin 3) :
    uses (assertTrue p a).edges c=(uses p.edges c || (c==0)) := by
  change uses (p.edges++[terminal p a]) c=_
  simp only [uses,List.any_append,List.any_cons,List.any_nil,Bool.or_false,terminal,irrelevance a.coord a.beyond c]
  congr 1
  exact BEq.comm

theorem bank_use {n : Nat} (t : Tape n) (is : List (Fin n)) (c : Fin 3) :
    uses (bank t is).plan.edges c=(uses t.plan.edges c || (!is.isEmpty && (c==2))) := by
  induction is generalizing t with
  | nil => simp [bank]
  | cons i is ih =>
    rw [bank,ih]
    change (uses (pushNeg t.plan (t.ports i true)).edges c || (!is.isEmpty && (c==2)))=_
    rw [neg_use]
    cases c == 2 <;> simp

theorem disjoin_use {n : Nat} (t : Tape n) (a : Port t.plan) (r : List (Literal n)) (c : Fin 3) :
    uses (disjoin t a r).tape.plan.edges c=(uses t.plan.edges c || !r.isEmpty) := by
  induction r generalizing t with
  | nil => simp [disjoin]
  | cons l r ih =>
    rw [disjoin,ih]
    change (uses (pushOr t.plan a (lookup t l)).edges c || !r.isEmpty)=_
    rw [or_use]
    simp

theorem finish_use {n : Nat} (t : Tape n) (r : List (Literal n)) (c : Fin 3) (nonempty : r≠[]) :
    uses (finish t r).plan.edges c=(uses t.plan.edges c || decide (0<r.length-1) || (c==0)) := by
  cases r with
  | nil => contradiction
  | cons l ls =>
    change uses (assertTrue _ _).edges c=_
    rw [terminal_use,disjoin_use]
    cases ls <;> simp

theorem emit_use {n : Nat} (t : Tape n) (rows : List (List (Literal n))) (c : Fin 3) (noEmpty : []∉rows) :
    uses (emit t rows).plan.edges c=(uses t.plan.edges c || decide (0<gates rows) || (!rows.isEmpty && (c==0))) := by
  induction rows generalizing t with
  | nil => simp [emit,gates]
  | cons r rs ih =>
    have head : r≠[] := by intro eq; exact noEmpty (eq ▸ List.mem_cons_self)
    have tail : []∉rs := fun h => noEmpty (List.mem_cons_of_mem _ h)
    have split : gates (r::rs)=r.length-1+gates rs := rfl
    rw [emit,ih _ tail,finish_use _ _ _ head,split]
    have sum : decide (0<r.length-1+gates rs) = (decide (0<r.length-1) || decide (0<gates rs)) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [sum]
    cases hc : c==0 <;> simp [hc,Bool.or_assoc]

theorem base_use (p : CNF) (c : Fin 3) : uses (base p).plan.edges c=(decide (0<p.n) && (c==2)) := by
  have root : uses (initial p.n).plan.edges c=(decide (0<p.n) && (c==2)) := by
    change uses (initialEdges p.n) c=_
    unfold uses initialEdges
    rw [List.any_map]
    have value (i : Fin p.n) : (fun e : PaletteLayout.Edge (3+p.n) => e.lo.val==c.val || e.hi.val==c.val)
        (across (2 : Fin 3) i) = (c==2) := by
      have after : 3≤(i.natAdd 3).val := Nat.le_add_right _ _
      simp only [across,irrelevance _ after c,Bool.or_false]
      exact BEq.comm
    simp only [Function.comp_def,value]
    cases p.n <;> cases c==2 <;> simp [List.finRange_succ]
  unfold base
  rw [bank_use,root]
  by_cases hn : 0<p.n
  · cases c==2 <;> simp [hn]
  · have empty : negativeIndices p=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i _
      exact hn (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    simp [empty,hn]

theorem plan_use (p : CNF) (noEmpty : []∉p.clauses) (c : Fin 3) :
    uses (plan p).edges c=if c=0 then !p.clauses.isEmpty else if c=1 then decide (0<gates p.clauses) else decide (0<p.n) := by
  unfold plan
  rw [emit_use _ _ _ noEmpty,base_use]
  have gate_clause : 0<gates p.clauses → p.clauses.isEmpty=false := by
    cases h : p.clauses <;> simp [gates]
  have gate_var : 0<gates p.clauses → 0<p.n := by
    intro live
    cases hn : p.n with
    | zero =>
      cases rows : p.clauses with
      | nil => simp [rows,gates] at live
      | cons row rest =>
        cases row with
        | nil => exact (noEmpty (by simp [rows])).elim
        | cons a rest => have fit := a.index.isLt; omega
    | succ n => omega
  have all : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide
  rcases all c with rfl|rfl|rfl <;> by_cases h : 0<gates p.clauses <;> simp_all

theorem retained_count (p : CNF) (noEmpty : []∉p.clauses) :
    (liveAnchors (plan p).pins (plan p).edges).length =
      (if p.clauses.isEmpty then 0 else 1)+(if 0<gates p.clauses then 1 else 0)+(if 0<p.n then 1 else 0) := by
  have test (c : Fin 3) : PaletteTrim.retained (plan p).edges (anchor (plan p).pins c)=uses (plan p).edges c := by
    have small := c.isLt
    have no : ¬3≤c.val := by omega
    unfold PaletteTrim.retained uses
    have first : decide (3≤(anchor (plan p).pins c).val)=false := decide_eq_false (show ¬3≤(anchor (plan p).pins c).val from no)
    rw [first,Bool.false_or]
    apply congrArg ((plan p).edges.any)
    funext e
    change (c.val==e.lo.val || c.val==e.hi.val)=(e.lo.val==c.val || e.hi.val==c.val)
    rw [show (c.val==e.lo.val)=(e.lo.val==c.val) from BEq.comm,
        show (c.val==e.hi.val)=(e.hi.val==c.val) from BEq.comm]
  have colors : List.finRange 3=[0,1,2] := by decide
  rw [liveAnchors,colors]
  simp only [test,plan_use p noEmpty]
  cases rows : p.clauses.isEmpty <;> by_cases g : 0<gates p.clauses <;> by_cases n : 0<p.n <;> simp [g,n]

theorem live_order (p : CNF) (noEmpty : []∉p.clauses) :
    (SatPaletteCompiler.output p).graph.n=p.n+(negativeIndices p).length+4*gates p.clauses+
      (if p.clauses.isEmpty then 0 else 1)+(if 0<gates p.clauses then 1 else 0)+(if 0<p.n then 1 else 0) := by
  rw [SatPaletteCompiler.output,ite_eq_right noEmpty]
  change (PaletteTrim.output (plan p).edges).graph.n=_
  rw [trim_order (plan p).pins,retained_count p noEmpty,(plan_size p noEmpty).1]
  omega

end NPFormal.PaletteAnchors
