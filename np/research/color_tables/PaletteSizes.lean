import SatPaletteCompiler
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PaletteSizes
open PaletteLayout PaletteCells PaletteTape

def gates {n : Nat} (rows : List (List (Literal n))) : Nat := (rows.map (fun r => r.length-1)).sum

theorem bank_size {n : Nat} (t : Tape n) (is : List (Fin n)) :
    (bank t is).plan.dim=t.plan.dim+is.length ∧ (bank t is).plan.edges.length=t.plan.edges.length+2*is.length := by
  induction is generalizing t with
  | nil => simp [bank]
  | cons i is ih =>
    have h := ih (negateAt t i)
    have head : (negateAt t i).plan.dim=t.plan.dim+1 ∧
        (negateAt t i).plan.edges.length=t.plan.edges.length+2 := by
      simp [negateAt,pushNeg,append,negEdges]
    constructor
    · rw [bank,h.1,head.1,List.length_cons]; omega
    · rw [bank,h.2,head.2,List.length_cons]; omega

theorem disjoin_size {n : Nat} (t : Tape n) (a : Port t.plan) (r : List (Literal n)) :
    (disjoin t a r).tape.plan.dim=t.plan.dim+4*r.length ∧
    (disjoin t a r).tape.plan.edges.length=t.plan.edges.length+10*r.length := by
  induction r generalizing t with
  | nil => simp [disjoin]
  | cons l r ih =>
    let mid := step t a (lookup t l)
    have h := ih mid.tape mid.result
    have head : mid.tape.plan.dim=t.plan.dim+4 ∧ mid.tape.plan.edges.length=t.plan.edges.length+10 := by
      simp [mid,step,pushOr,append,orEdges]
    change (disjoin mid.tape mid.result r).tape.plan.dim=_ ∧ (disjoin mid.tape mid.result r).tape.plan.edges.length=_
    constructor
    · rw [h.1,head.1,List.length_cons]; omega
    · rw [h.2,head.2,List.length_cons]; omega

theorem finish_size {n : Nat} (t : Tape n) (r : List (Literal n)) (nonempty : r≠[]) :
    (finish t r).plan.dim=t.plan.dim+4*(r.length-1) ∧
      (finish t r).plan.edges.length=t.plan.edges.length+10*(r.length-1)+1 := by
  cases r with
  | nil => contradiction
  | cons l ls =>
    have h := disjoin_size t (lookup t l) ls
    exact ⟨by simpa [finish,assertTrue,restrict] using h.1,
      by simp [finish,assertTrue,restrict,h.2]⟩

theorem emit_size {n : Nat} (t : Tape n) (rows : List (List (Literal n))) (noEmpty : []∉rows) :
    (emit t rows).plan.dim=t.plan.dim+4*gates rows ∧
      (emit t rows).plan.edges.length=t.plan.edges.length+10*gates rows+rows.length := by
  induction rows generalizing t with
  | nil => simp [emit,gates]
  | cons r rs ih =>
    have head : r≠[] := by intro eq; exact noEmpty (eq ▸ List.mem_cons_self)
    have tail : []∉rs := fun h => noEmpty (List.mem_cons_of_mem _ h)
    have first := finish_size t r head
    have later := ih (finish t r) tail
    have split : gates (r::rs)=r.length-1+gates rs := rfl
    constructor
    · rw [emit,later.1,first.1,split]; omega
    · rw [emit,later.2,first.2,split,List.length_cons]; omega

theorem plan_size (p : CNF) (noEmpty : []∉p.clauses) :
    (plan p).dim=3+p.n+(negativeIndices p).length+4*gates p.clauses ∧
    (plan p).edges.length=p.n+2*(negativeIndices p).length+10*gates p.clauses+p.clauses.length := by
  have root := bank_size (initial p.n) (negativeIndices p)
  have later := emit_size (base p) p.clauses noEmpty
  unfold plan
  constructor
  · rw [later.1,base,root.1]; rfl
  · rw [later.2,base,root.2]; simp [initial,start,initialEdges]

def liveAnchors {n : Nat} (pins : 3≤n) (es : List (PaletteLayout.Edge n)) : List (Fin 3) :=
  (List.finRange 3).filter (fun i => PaletteTrim.retained es (anchor pins i))

theorem trim_order {n : Nat} (pins : 3≤n) (es : List (PaletteLayout.Edge n)) :
    (PaletteTrim.output es).graph.n=n-3+(liveAnchors pins es).length := by
  let k := n-3
  have shape : n=3+k := by omega
  revert es pins
  rw [shape]
  intro pins es
  change ((List.finRange (3+k)).filter (PaletteTrim.retained es)).length=3+k-3+(liveAnchors pins es).length
  rw [List.finRange,List.ofFn_add,List.filter_append,List.length_append]
  have tail : ((List.ofFn fun i : Fin k => i.natAdd 3).filter (PaletteTrim.retained es)).length=k := by
    rw [List.filter_eq_self.mpr, List.length_ofFn]
    intro v h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp [PaletteTrim.retained,Fin.val_natAdd]
  rw [tail]
  have first : (List.ofFn fun i : Fin 3 => Fin.castLE pins i)= (List.finRange 3).map (anchor pins) := by
    simp [List.finRange,List.map_ofFn,anchor,Function.comp_def]
  rw [first,List.filter_map,List.length_map]
  change (liveAnchors pins es).length+k=_
  omega

theorem trim_edges {n : Nat} (es : List (PaletteLayout.Edge n)) :
    (PaletteTrim.output es).graph.edges.length=((PaletteTrim.reduced es).map PaletteTrim.pair).eraseDups.length :=
  (List.mergeSort_perm _ _).length_eq

theorem retained_minimum {n : Nat} (es : List (PaletteLayout.Edge n)) (candidate : List (Fin n))
    (old : ∀ v,3≤v.val → v∈candidate)
    (incidence : ∀ e∈es,e.lo∈candidate ∧ e.hi∈candidate) :
    (PaletteTrim.output es).graph.n≤candidate.length := by
  apply List.Nodup.length_le_of_subset (PaletteTrim.labels_nodup es)
  intro v seen
  have present := (List.mem_filter.mp seen).2
  rw [PaletteTrim.retained,Bool.or_eq_true] at present
  rcases present with high|incident
  · exact old v (of_decide_eq_true high)
  · obtain ⟨e,he,point⟩ := List.any_eq_true.mp incident
    rcases Bool.or_eq_true_iff.mp point with lo|hi
    · exact (eq_of_beq lo).symm ▸ (incidence e he).1
    · exact (eq_of_beq hi).symm ▸ (incidence e he).2

end NPFormal.PaletteSizes
