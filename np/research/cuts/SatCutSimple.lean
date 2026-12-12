import WeightedCutSizes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatCutSimple

abbrev Key := Nat × Nat

def key {n : Nat} (e : CutBridge.Edge n) : Key := (e.first.val,e.second.val)

def keys {n : Nat} (es : List (CutBridge.Edge n)) : List Key := es.map key

def signedKey {n : Nat} (e : SignedCut.Edge n) : Key := (e.first.val,e.second.val)

theorem disjoint_ranges {xs ys : List Key} (n : Nat)
    (left : ∀ a∈xs,a.2<n) (right : ∀ b∈ys,n≤b.2) :
    ∀ a∈xs,∀ b∈ys,a≠b := by
  intro a ha b hb eq
  have lt := left a ha
  have le := right b hb
  rw [eq] at lt
  omega

theorem keys_bound {n : Nat} (es : List (CutBridge.Edge n)) (k : Key) (h : k∈keys es) : k.2<n := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  exact e.second.isLt

theorem paths_pairwise {A : Type} (ls : List A) (f : A → List Key) (unique : ls.Nodup)
    (inside : ∀ i∈ls,(f i).Nodup)
    (between : ∀ i j,i≠j → ∀ a∈f i,∀ b∈f j,a≠b) : (ls.flatMap f).Nodup := by
  exact List.pairwise_flatMap.mpr ⟨inside,unique.imp (fun ne => between _ _ ne)⟩

theorem path_key_bounds {n p : Nat} (b : Fin n) (neg : Bool) (i : Fin p)
    (x : Key) (member : x∈keys (HardPathGraph.pathEdges p b neg i)) :
    n+1+i.val*HardPathGraph.insideWidth neg≤x.2 ∧
      x.2<n+1+(i.val+1)*HardPathGraph.insideWidth neg := by
  cases neg
  · change x∈[(b.val,n+1+(i.val*1+0)),(n,n+1+(i.val*1+0))] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> simp [HardPathGraph.insideWidth] <;> omega
  · change x∈[(b.val,n+1+i.val*2),(n+1+i.val*2,n+1+(i.val*2+1)),
      (n,n+1+(i.val*2+1))] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> simp only [HardPathGraph.insideWidth,ite_true] <;> omega

theorem path_unique {n p : Nat} (b : Fin n) (neg : Bool) (i : Fin p) :
    (keys (HardPathGraph.pathEdges p b neg i)).Nodup := by
  have fit := b.isLt
  cases neg
  · change [(b.val,n+1+(i.val*1+0)),(n,n+1+(i.val*1+0))].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_false_eq_true,and_true,
      List.nodup_nil,Prod.mk.injEq]
    omega
  · change [(b.val,n+1+i.val*2),(n+1+i.val*2,n+1+(i.val*2+1)),(n,n+1+(i.val*2+1))].Nodup
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_false_eq_true,and_true,
      List.nodup_nil,Prod.mk.injEq]
    omega

theorem bundle_keys {n p : Nat} (neg : Bool) (a b : Fin n) :
    (keys (HardPathGraph.edges p neg a b)).Nodup ∧
      ∀ e∈keys (HardPathGraph.edges p neg a b),n≤e.2 := by
  have eq : keys (HardPathGraph.edges p neg a b) = (a.val,n)::
      (List.finRange p).flatMap (fun i => keys (HardPathGraph.pathEdges p b neg i)) := by
    simp [HardPathGraph.edges,keys,List.map_flatMap,key,HardPathGraph.cloneEdge,
      HardPathGraph.old,HardPathGraph.clone]
  rw [eq]
  have high (x : Key) (seen : x∈(List.finRange p).flatMap (fun i => keys (HardPathGraph.pathEdges p b neg i))) :
      n<x.2 := by
    obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp seen
    have h := (path_key_bounds b neg i x hit).1
    omega
  refine ⟨List.nodup_cons.mpr ⟨fun h => (Nat.lt_irrefl n) (high _ h),?_⟩,?_⟩
  · apply paths_pairwise _ _ (List.nodup_finRange _) (fun i _ => path_unique b neg i)
    intro i j ne x hx y hy same
    have distinct : i.val ≠ j.val := fun h => ne (Fin.ext h)
    have ix := path_key_bounds b neg i x hx
    have jy := path_key_bounds b neg j y hy
    rw [same] at ix
    cases neg <;> simp [HardPathGraph.insideWidth] at ix jy <;> omega
  · intro x seen
    rcases List.mem_cons.mp seen with rfl|h
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (high _ h)

open CutPathPlan

def baseKeys {n : Nat} (p : Plan n) : List Key := (keys p.edges).filter (fun k => decide (k.2<n))

def directKey {n : Nat} : Job n → Option Key
  | .direct e => some (key e)
  | .bundle _ _ => none

theorem retained_keys {n m : Nat} (h : n≤m) (es : List (CutBridge.Edge n)) :
    keys (es.map (keptEdge h))=keys es := by
  rw [keys,List.map_map]
  rfl

theorem build_keys {n : Nat} (paths : Nat) (enough : 2≤paths) (p : Plan n) (jobs : List (Job n))
    (old : (keys p.edges).Nodup) (future : (baseKeys p++jobs.filterMap directKey).Nodup) :
    (keys (build paths enough p jobs).edges).Nodup := by
  induction jobs generalizing p with
  | nil => exact old
  | cons j rest ih =>
    rw [build]
    cases j with
    | direct e =>
      have h : keys (putDirect p e).edges = keys p.edges++[key e] := by
        simp only [putDirect,keys,List.map_append,List.map_cons,List.map_nil]
        rfl
      have fit : (key e).2<n := e.second.isLt
      have bases : baseKeys (putDirect p e)=baseKeys p++[key e] := by
        simp [baseKeys,h,List.filter_append,fit]
      apply ih (putDirect p e)
      · rw [h,List.nodup_append]
        refine ⟨old,by simp,?_⟩
        intro a ha b hb equal
        have same : b=key e := List.mem_singleton.mp hb
        have existing : key e∈baseKeys p := List.mem_filter.mpr ⟨equal.trans same ▸ ha,by simp [fit]⟩
        exact (List.nodup_append.mp future).2.2 _ existing _ (by simp [directKey]) rfl
      · simpa only [bases,List.append_assoc,List.singleton_append,List.filterMap_cons,directKey] using future
    | bundle e neg =>
      let a := retained p.contains e.first
      let b := retained p.contains e.second
      let block := keys (HardPathGraph.edges paths neg a b)
      have h : keys (putBundle p paths enough e neg).edges=keys p.edges++block := by
        unfold putBundle
        change keys (_++HardPathGraph.edges paths neg a b)=_
        simp only [keys,List.map_append]
        rw [← keys,retained_keys]
        rfl
      have blockProof := bundle_keys (p:=paths) neg a b
      have bases : baseKeys (putBundle p paths enough e neg)=baseKeys p := by
        simp only [baseKeys,h,List.filter_append]
        have empty : block.filter (fun k => decide (k.2<n))=[] := by
          apply List.filter_eq_nil_iff.mpr
          intro k hit
          have larger := blockProof.2 k hit
          have old := p.contains
          simpa using (show ¬k.2<n by omega)
        rw [empty,List.append_nil]
      apply ih (putBundle p paths enough e neg)
      · rw [h,List.nodup_append]
        exact ⟨old,blockProof.1,disjoint_ranges p.dim (keys_bound p.edges) blockProof.2⟩
      · simpa only [bases,List.filterMap_cons,directKey] using future

theorem direct_sublist {n : Nat} (es : List (SignedCut.Edge n)) :
    List.Sublist ((es.flatMap WeightedCutExpansion.jobsFor).filterMap directKey) (es.map signedKey) := by
  induction es with
  | nil => exact List.Sublist.slnil
  | cons e rest ih =>
    have same : (WeightedCutExpansion.jobsFor e).filterMap directKey =
        (if e.amount=1 then [signedKey e] else []) := by
      by_cases h : e.amount=1
      · simp [WeightedCutExpansion.jobsFor,h,directKey,WeightedCutExpansion.unweighted,signedKey,key]
      · simp [WeightedCutExpansion.jobsFor,h,directKey,List.filterMap_replicate]
    rw [List.flatMap_cons,List.filterMap_append,same,List.map_cons]
    split
    · exact ih.cons_cons _
    · exact ih.cons _

theorem weighted (p : SignedCut.Instance) (paths : Nat) (enough : 2≤paths)
    (unique : (p.edges.map signedKey).Nodup) :
    (keys (WeightedCutExpansion.output p paths enough).edges).Nodup := by
  let plan := WeightedCutExpansion.plan p paths enough
  have h : (keys plan.edges).Nodup := by
    apply build_keys paths enough (start p.n) (WeightedCutExpansion.jobs p) (by simp [start,keys])
    simpa [baseKeys,start,keys,WeightedCutExpansion.jobs] using (direct_sublist p.edges).nodup unique
  exact ((List.mergeSort_perm plan.edges WeightedCutExpansion.earlier).map key).nodup_iff.mpr h

def pairKey {n : Nat} (q : QuadraticMonomials.Pair n) : Key := (q.first.val+1,q.second.val+1)

theorem packed_keys {n : Nat} (p : QuadraticMonomials.Polynomial n) (qs : List (QuadraticMonomials.Pair n)) :
    List.Sublist ((QuadraticNormalize.pack p qs).map (fun t => signedKey (QuboSignedCut.pair t))) (qs.map pairKey) := by
  induction qs with
  | nil => exact List.Sublist.slnil
  | cons q qs ih =>
    by_cases zero : QuadraticNormalize.coefficient p (.quadratic q)=0
    · simpa only [QuadraticNormalize.pack,List.filterMap_cons,dite_eq_left zero,List.map_cons] using ih.cons (pairKey q)
    · simpa only [QuadraticNormalize.pack,List.filterMap_cons,dite_eq_right zero,List.map_cons,
        signedKey,QuboSignedCut.pair,pairKey,Fin.val_succ] using ih.cons_cons (pairKey q)

theorem raw_keys (p : CNF) : ((QuboSignedCut.raw (SatCutTape.instanceOf p)).edges.map signedKey).Nodup := by
  let polynomial := (SatCutTape.plan p).polynomial
  let q := SatCutTape.instanceOf p
  let anchors := (List.finRange q.n).map (QuboSignedCut.anchor q)
  let pairs := q.terms.map QuboSignedCut.pair
  have h : ((anchors++pairs).map signedKey).Nodup := by
    rw [List.map_append,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · rw [List.map_map]
      exact (List.nodup_finRange _).map _ (fun i j ne eq => ne (Fin.ext (by
        have same := congrArg Prod.snd eq
        change i.val+1=j.val+1 at same
        omega)))
    · rw [List.map_map]
      apply (packed_keys polynomial _).nodup
      exact (QuadraticNormalize.ordered_pairs_nodup polynomial).map _ (fun q r ne eq => ne (by
        have firstEq := congrArg Prod.fst eq
        have secondEq := congrArg Prod.snd eq
        change q.first.val+1=r.first.val+1 at firstEq
        change q.second.val+1=r.second.val+1 at secondEq
        have a : q.first=r.first := Fin.ext (by omega)
        have b : q.second=r.second := Fin.ext (by omega)
        cases q; cases r
        cases a; cases b
        rfl))
    · intro a ha b hb eq
      obtain ⟨ea,hea,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hea
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
      have same := congrArg Prod.fst eq
      change 0=t.first.val+1 at same
      omega
  exact ((List.filter_sublist (l:=anchors++pairs)).map signedKey).nodup h

theorem signed_keys (p : CNF) : ((SatCutCompiler.signed p).edges.map signedKey).Nodup := by
  unfold SatCutCompiler.signed QuboSignedCut.output SignedCut.normalize
  rw [List.map_map]
  exact raw_keys p

theorem unit_keys (p : CNF) : (keys (SatCutUnits.output p).edges).Nodup := by
  open SatCutUnits in
  let pos := (indices p true).map (positiveEdge p)
  let neg := (List.finRange (indices p false).length).flatMap (fun i => [startEdge p i,terminalEdge p i])
  have left (a : Key) (ha : a∈keys pos) : a.2<p.n+1 := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    change i.val+1<p.n+1
    have fit := i.isLt
    omega
  have bounds (i : Fin (indices p false).length) (a : Key)
      (ha : a∈[key (startEdge p i),key (terminalEdge p i)]) : a.2=p.n+1+i.val := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> rfl
  have negKeys : keys neg=(List.finRange (indices p false).length).flatMap
      (fun i => [key (startEdge p i),key (terminalEdge p i)]) := by
    simp only [keys,neg,List.map_flatMap,List.map_cons,List.map_nil]
  have h : (keys (edges p)).Nodup := by
    change (keys (pos++neg)).Nodup
    rw [keys,List.map_append,List.nodup_append,← keys,← keys]
    refine ⟨?_,?_,disjoint_ranges (p.n+1) left ?_⟩
    · dsimp [keys,pos]
      rw [List.map_map]
      exact (List.filter_sublist.nodup (List.nodup_finRange _)).map _ (fun i j ne eq => ne (Fin.ext (by
        have same := congrArg Prod.snd eq
        change i.val+1=j.val+1 at same
        omega)))
    · rw [negKeys]
      apply paths_pairwise _ _ (List.nodup_finRange _)
      · intro i _
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_false_eq_true,and_true,List.nodup_nil]
        intro eq
        have same := congrArg Prod.fst eq
        change 0=((indices p false).get i).val+1 at same
        omega
      · intro i j ne a ha b hb equal
        have ia := bounds i a ha
        have jb := bounds j b hb
        rw [equal] at ia
        exact ne (Fin.ext (by omega))
    · intro a ha
      rw [negKeys] at ha
      obtain ⟨i,_,seen⟩ := List.mem_flatMap.mp ha
      rw [bounds i a seen]
      exact Nat.le_add_right _ _
  exact ((List.mergeSort_perm (edges p) WeightedCutExpansion.earlier).map key).nodup_iff.mpr h

theorem sat (compact : Bool) (p : CNF) : (keys (SatCutCompiler.output compact p).edges).Nodup := by
  by_cases empty : []∈p.clauses
  · rw [SatCutCompiler.output,ite_eq_left empty]
    exact List.nodup_nil
  · by_cases units : SatCutUnits.allUnits p=true
    · by_cases bad : SatCutUnits.conflict p=true
      · rw [SatCutCompiler.output,ite_eq_right empty,ite_eq_left units,ite_eq_left bad]
        exact List.nodup_nil
      · rw [SatCutCompiler.output,ite_eq_right empty,ite_eq_left units,ite_eq_right bad]
        exact unit_keys p
    · rw [SatCutCompiler.output,ite_eq_right empty,ite_eq_right units]
      exact weighted _ _ _ (signed_keys p)

theorem zero_soft (p : SignedCut.Instance) (paths : Nat) (enough : 2≤paths)
    (zero : WeightedCutExpansion.soft p=0) :
    WeightedCutExpansion.output p paths enough=⟨p.n,[],p.threshold⟩ := by
  open WeightedCutExpansion in
  have zeroWeight (e : SignedCut.Edge p.n) (he : e∈p.edges) : e.amount=0 := by
    have all := List.sum_eq_zero_iff_forall_eq_nat.mp zero
    exact Int.natAbs_eq_zero.mp (all _ (List.mem_map.mpr ⟨e,he,rfl⟩))
  have empty : jobs p=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j present
    obtain ⟨e,he,hj⟩ := List.mem_flatMap.mp present
    simp [jobsFor,zeroWeight e he] at hj
  have noPos : count p.edges positiveClones=0 := by
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    simp [positiveClones,zeroWeight e he]
  have noNeg : negatives p=0 := by
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    simp [negativeClones,zeroWeight e he]
  have noHard : hard p paths=0 := by
    simp [hard,noPos,show count p.edges negativeClones=0 from noNeg]
  have q : plan p paths enough=start p.n := by rw [plan,empty,build]
  unfold output
  generalize plan p paths enough = r at q ⊢
  subst r
  simp [start,noNeg,noHard]

end NPFormal.SatCutSimple
