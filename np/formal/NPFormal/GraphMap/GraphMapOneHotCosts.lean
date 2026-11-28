import NPFormal.GraphMap.GraphMapOneHotReduction
import NPFormal.GraphSubset.SubsetCardinality
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphMapOneHotCosts
open GraphMapRelations GadgetSubstitution GraphMapOneHot
open GraphMapData (Instance)
open GraphMapTables (PairAt requirements tuples test)
open SubsetCardinality (destinationParameters)

theorem pairs_count (p : Instance) : (GraphMapOneHot.pairs p).length=p.targets*p.targets := by
  simp [GraphMapOneHot.pairs,List.length_flatMap,List.length_map,List.map_const']

theorem pairs_unique (p : Instance) : (GraphMapOneHot.pairs p).Nodup := by
  unfold GraphMapOneHot.pairs
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro a _
    exact (List.nodup_finRange p.targets).map _ (fun _ _ neq same => neq (congrArg Prod.snd same))
  · apply (List.nodup_finRange p.targets).imp
    intro a b neq x inA y inB same
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp inA
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp inB
    exact neq (congrArg Prod.fst same)

theorem accepted_count (mode : Mode) (p : Instance) (e : PairAt p) :
    ((GraphMapOneHot.pairs p).filter (fun ab => test mode p e ab.1 ab.2)).length=(tuples mode p e).length := by
  simp [GraphMapOneHot.pairs,tuples,List.filter_flatMap,List.filter_map,List.length_flatMap,
    List.map_map,Function.comp_def]

theorem filter_partition {A : Type} (xs : List A) (check : A → Bool) :
    (xs.filter check).length+(xs.filter (fun x => !(check x))).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    cases pass : check x <;> simp only [pass,List.filter_cons,Bool.not_true,Bool.not_false,
      ite_true,Bool.false_eq_true,ite_false,List.length_cons] <;> omega

theorem rejected_count (mode : Mode) (p : Instance) (e : PairAt p) :
    (rejected mode p e).length=p.targets*p.targets-(tuples mode p e).length := by
  have cut := filter_partition (GraphMapOneHot.pairs p) (fun ab => test mode p e ab.1 ab.2)
  rw [pairs_count,accepted_count mode p e] at cut
  change (tuples mode p e).length+(rejected mode p e).length=_ at cut
  omega

/-- A competing local binary-exclusion list uses the same two one-hot
    blocks and realizes the whole allowed-pair relation on those blocks. -/
theorem local_exclusion_minimum (mode : Mode) (p : Instance) (e : PairAt p)
    (competitor : List (Fin p.targets × Fin p.targets))
    (soundComplete : ∀ ab, ab ∉ competitor ↔ requirements mode p e ab.1 ab.2) :
    (rejected mode p e).length≤competitor.length := by
  classical
  have unique : (rejected mode p e).Nodup := (pairs_unique p).filter _
  apply unique.length_le_of_subset
  intro ab bad
  apply Classical.byContradiction
  intro missing
  exact (mem_rejected mode p e ab).mp bad ((soundComplete ab).mp missing)

def conflicts (mode : Mode) (p : Instance) : Nat :=
  ((GraphMapTables.selected mode p).map (fun e => p.targets*p.targets-(tuples mode p e).length)).sum

theorem replicate_append {A : Type} (a : A) (n m : Nat) :
    List.replicate n a ++ List.replicate m a=List.replicate (n+m) a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_add]

theorem conflict_lengths (mode : Mode) (p : Instance) :
    (conflictRows mode p).map List.length=List.replicate (conflicts mode p) 2 := by
  have length (es : List (PairAt p)) :
      ((es.flatMap (fun e => (rejected mode p e).map (exclusion e))).map List.length)=
        List.replicate ((es.map (fun e => p.targets*p.targets-(tuples mode p e).length)).sum) 2 := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have head : ((rejected mode p e).map (exclusion e)).map List.length=
          List.replicate ((rejected mode p e).length) 2 := by
        simp [List.map_map,Function.comp_def,exclusion,List.map_const']
      simp only [List.flatMap_cons,List.map_append,List.map_cons,List.sum_cons,ih,head,
        rejected_count,replicate_append]
  exact length _

theorem domain_lengths (p : Instance) (v : Fin p.sources) :
    (PermutationMatrix.oneRows p.targets (Prod.mk v)).map List.length=
      p.targets::List.replicate (p.targets*(p.targets-1)/2) 2 := by
  simp [PermutationMatrix.oneRows,List.map_map,Function.comp_def,FinitePairCounts.pairs_length,List.map_const']

theorem lengths (mode : Mode) (p : Instance) :
    (rows mode p).map List.length=
      (List.replicate p.sources (p.targets::List.replicate (p.targets*(p.targets-1)/2) 2)).flatten
        ++ List.replicate (conflicts mode p) 2 := by
  simp only [rows,List.map_append,conflict_lengths,domainRows,List.map_flatMap,domain_lengths]
  have law (vs : List (Fin p.sources)) (r : List Nat) :
      vs.flatMap (fun _ => r)=(List.replicate vs.length r).flatten := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [List.flatMap_cons,List.replicate_succ,ih]
  rw [law,List.length_finRange]

theorem list_stats (h n c : Nat) (many : 0<n) (large : 2≤h) :
    let widths := (List.replicate n (h::List.replicate (h*(h-1)/2) 2)).flatten ++ List.replicate c 2
    widths.length=n*(1+h*(h-1)/2)+c ∧ widths.sum=n*(h+2*(h*(h-1)/2))+2*c ∧
      widths.foldr Nat.max 0=h := by
  let d := h*(h-1)/2
  let cell := h::List.replicate d 2
  change ((List.replicate n cell).flatten ++ List.replicate c 2).length=n*(1+d)+c ∧
    ((List.replicate n cell).flatten ++ List.replicate c 2).sum=n*(h+2*d)+2*c ∧
    ((List.replicate n cell).flatten ++ List.replicate c 2).foldr Nat.max 0=h
  have blockStats (k : Nat) :
      (List.replicate k cell).flatten.length=k*(1+d) ∧
      (List.replicate k cell).flatten.sum=k*(h+2*d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ,List.flatten_cons,List.length_append,List.sum_append,ih,
        cell,List.length_cons,List.length_replicate,List.sum_cons,List.sum_replicate_nat,Nat.add_mul,Nat.one_mul]
      constructor
      · omega
      · rw [Nat.mul_comm d 2]
        omega
  have blockWidth (k seed : Nat) (le : seed≤h) :
      ((List.replicate k cell).flatten).foldr Nat.max seed=if k=0 then seed else h := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,List.flatten_cons,List.foldr_append,ih]
      have carry : (if k=0 then seed else h)≤h := by split <;> omega
      have extend (r a : Nat) (ha : a≤h) : (List.replicate r 2).foldr Nat.max a≤h := by
        induction r with
        | zero => exact ha
        | succ r prev =>
          rw [List.replicate_succ,List.foldr_cons]
          exact Nat.max_le.mpr ⟨large,prev⟩
      have after := extend d _ carry
      change max h ((List.replicate d 2).foldr Nat.max _)=_
      simp [Nat.max_eq_left after]
  simp only [List.length_append,List.length_replicate,List.sum_append,List.sum_replicate_nat,
    List.foldr_append,(blockStats n).1,(blockStats n).2]
  refine ⟨by simp,?_,?_⟩
  · rw [Nat.mul_comm c 2]
  · rw [blockWidth n _ (by rw [SubsetCardinality.conflict_width]; split <;> omega)]
    simp [Nat.ne_of_gt many]

theorem live_parameters (mode : Mode) (p : Instance) (source : 0<p.sources) (host : 2≤p.targets) :
    let h := p.targets
    let n := p.sources
    let c := conflicts mode p
    destinationParameters (live mode p (by omega))=
      (n*h,n*(1+h*(h-1)/2)+c,n*(h+2*(h*(h-1)/2))+2*c,h) := by
  dsimp only
  rw [live,SubsetCardinality.formula_parameters]
  have shape : (liveRows mode p (by omega)).map List.length=(rows mode p).map List.length := by
    simp [liveRows,FiniteCNF.reindex,substitute,List.map_map,Function.comp_def]
  have counts := congrArg List.length shape
  simp only [List.length_map] at counts
  have total := list_stats p.targets p.sources (conflicts mode p) source host
  have len := congrArg List.length (lengths mode p)
  simp only [List.length_map] at len
  simp only [counts,len,shape,lengths,ClauseCosts.width]
  exact Prod.ext rfl (Prod.ext total.1 (Prod.ext total.2.1 total.2.2))

theorem parameters (mode : Mode) (p : Instance) :
    let h := p.targets
    let n := p.sources
    let c := conflicts mode p
    destinationParameters ((GraphMapOneHotReduction.reduction mode).map p)=
      if n=0 then (0,0,0,0)
      else if h=0 then (0,1,0,0)
      else if GraphMapOneHotReduction.exceeds mode p then (0,1,0,0)
      else if h=1 then if GraphMapOneHotReduction.edgeFree p then (0,0,0,0) else (0,1,0,0)
      else if GraphMapOneHotReduction.hasEmptyRelation mode p then (0,1,0,0)
      else (n*h,n*(1+h*(h-1)/2)+c,n*(h+2*(h*(h-1)/2))+2*c,h) := by
  by_cases empty : p.sources=0
  · simp only [GraphMapOneHotReduction.reduction,GraphMapOneHotReduction.compile,
      GraphMapOneHotReduction.compileWith,empty,dite_eq_left,ite_true]
    rfl
  · simp only [GraphMapOneHotReduction.reduction,GraphMapOneHotReduction.compile,
      GraphMapOneHotReduction.compileWith,empty,dite_eq_right,ite_false]
    by_cases host : p.targets=0
    · simp only [host,dite_eq_left,ite_true]; rfl
    · simp only [host,dite_eq_right,ite_false]
      by_cases doesNotFit : GraphMapOneHotReduction.exceeds mode p
      · simp only [doesNotFit,dite_eq_left,ite_true]; rfl
      · simp only [doesNotFit,dite_eq_right,ite_false]
        by_cases one : p.targets=1
        · simp only [one,dite_eq_left,ite_true]
          by_cases free : GraphMapOneHotReduction.edgeFree p=true <;>
            simp only [free,dite_eq_left,dite_eq_right,ite_true,ite_false] <;> rfl
        · simp only [one,dite_eq_right,ite_false]
          by_cases bad : GraphMapOneHotReduction.hasEmptyRelation mode p=true
          · simp only [bad,dite_eq_left,ite_true]; rfl
          · simp only [bad,dite_eq_right,ite_false]
            exact live_parameters mode p (by omega) (by omega)

end NPFormal.GraphMapOneHotCosts
