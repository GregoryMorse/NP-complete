import WalkClauseRows
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkClauseSemantics
open WalkPadding WalkWords WalkDomains WalkClauseRows GadgetSubstitution

abbrev left {n : Nat} := @PathVerifierRows.left n
abbrev right {n : Nat} := @PathVerifierRows.right n

theorem step_index {n : Nat} (i j : Fin n) (next : j.val=i.val+1) :
    ∃ k : Fin (n-1), left k=i ∧ right k=j := by
  have fits := j.isLt
  exact ⟨⟨i.val,by omega⟩,rfl,Fin.ext next.symm⟩

theorem neg_true {n : Nat} (w : Fin n → Bool) (l : Signed (Fin n)) : l.neg.eval w=true ↔ l.eval w≠true := by
  cases l with | mk i b => cases b <;> cases w i <;> simp [Signed.neg,Signed.eval]

theorem suffix_check (g : WalkWords.Instance) (cyclic : Bool) (w : StructuralWord g cyclic) :
    Excludes w (suffixTests g cyclic) ↔ NoGap w.val := by
  constructor
  · intro rows i j next absent
    by_cases early : minimum g cyclic≤i.val
    · obtain ⟨k,hi,hj⟩ := step_index i j next
      subst i
      subst j
      let a : {i : Fin (g.n-1) // minimum g cyclic≤i.val} := ⟨k,early⟩
      have later : minimum g cyclic≤(right k).val := Nat.le_trans early (Nat.le_succ k.val)
      have member : a∈forwardPositions g cyclic := listed a
      intro active
      apply rows _ (List.mem_map.mpr ⟨a,member,rfl⟩)
      apply (true_pair w _ _).mpr
      exact ⟨(read_end g cyclic w _ early).mpr absent,
        (neg_true _ _).mpr (fun yes => (read_end g cyclic w _ later).mp yes active)⟩
    · exact False.elim (absent (w.property i (by omega)))
  · intro nogap row member
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp member
    intro both
    have bits := (true_pair w _ _).mp both
    have absent := (read_end g cyclic w _ k.property).mp bits.1
    have later : minimum g cyclic≤(right k.val).val := Nat.le_trans k.property (Nat.le_succ k.val.val)
    exact (neg_true _ _).mp bits.2 ((read_end g cyclic w _ later).mpr (nogap _ _ rfl absent))

theorem rejects_real (g : WalkWords.Instance) (cyclic : Bool) (w : StructuralWord g cyclic)
    (i j a b : Fin g.n) : TrueAll w [real g cyclic i a,real g cyclic j b] ↔
      w.val i=a.castSucc ∧ w.val j=b.castSucc := by
  rw [true_pair,read_real,read_real]

theorem repeat_check (g : WalkWords.Instance) (cyclic : Bool) (w : StructuralWord g cyclic) :
    Excludes w (repeats g cyclic) ↔ ∀ i j,i.val<j.val → Present w.val i → Present w.val j → w.val i≠w.val j := by
  constructor
  · intro rejects i j ordered live _ same
    let a := get w.val i live
    have found : (i,j)∈PermutationMatrix.pairs g.n := (PermutationMatrix.mem_pairs _ _ _).mpr ordered
    have member : [real g cyclic i a,real g cyclic j a]∈repeats g cyclic :=
      List.mem_flatMap.mpr ⟨(i,j),found,List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩⟩
    exact rejects _ member ((rejects_real g cyclic w i j a a).mpr
      ⟨matches_real w i live,same.symm.trans (matches_real w i live)⟩)
  · intro simple row member live
    obtain ⟨⟨i,j⟩,ordered,found⟩ := List.mem_flatMap.mp member
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp found
    have ⟨x,y⟩ := (rejects_real g cyclic w i j a a).mp live
    exact simple i j ((PermutationMatrix.mem_pairs _ _ _).mp ordered) (live_of_match i a x)
      (live_of_match j a y) (x.trans y.symm)

abbrev Simple {g : WalkWords.Instance} {cyclic : Bool} (w : StructuralWord g cyclic) :=
  ∀ i j,i.val<j.val → Present w.val i → Present w.val j → w.val i≠w.val j

theorem step_check (g : WalkWords.Instance) (cyclic : Bool) (w : StructuralWord g cyclic) (simple : Simple w) :
    Excludes w (stepTests g cyclic) ↔
      ∀ i j,j.val=i.val+1 → ∀ (a : Present w.val i) (b : Present w.val j),g.adjacent (get w.val i a) (get w.val j b)=true := by
  constructor
  · intro rules i j step a b
    let u := get w.val i a
    let v := get w.val j b
    have diff : u≠v := fun eq => simple i j (by omega) a b
      ((matches_real w i a).trans ((congrArg Fin.castSucc eq).trans (matches_real w j b).symm))
    cases edge : g.adjacent u v with
    | true => rfl
    | false =>
      obtain ⟨k,leftAt,rightAt⟩ := step_index i j step
      have absent : (u,v)∈HamiltonianMatrix.forbidden g.adjacent := (HamiltonianMatrix.mem_forbidden _ _ _).mpr ⟨diff,edge⟩
      have member : [real g cyclic i u,real g cyclic j v]∈stepTests g cyclic := List.mem_flatMap.mpr
        ⟨k,List.mem_finRange k,List.mem_map.mpr ⟨(u,v),absent,by
          change [real g cyclic (left k) u,real g cyclic (right k) v]=_
          rw [leftAt,rightAt]⟩⟩
      exact False.elim (rules _ member ((rejects_real g cyclic w i j u v).mpr ⟨matches_real w i a,matches_real w j b⟩))
  · intro steps row member yes
    obtain ⟨i,_,found⟩ := List.mem_flatMap.mp member
    obtain ⟨⟨a,b⟩,absent,rfl⟩ := List.mem_map.mp found
    have ⟨x,y⟩ := (rejects_real g cyclic w (left i) (right i) a b).mp yes
    have edge := steps (left i) (right i) rfl (live_of_match _ _ x) (live_of_match _ _ y)
    rw [get_of_match _ _ x,get_of_match _ _ y,((HamiltonianMatrix.mem_forbidden _ _ _).mp absent).2] at edge
    contradiction

theorem root_check (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) (w : StructuralWord g cyclic) :
    Excludes w (rootTests g cyclic large) ↔
      (cyclic=true → ∀ i j,i.val=0 → Present w.val i → Present w.val j → (w.val i).val≤(w.val j).val) := by
  cases cyclic with
  | false => simp [rootTests,Excludes]
  | true =>
    simp only [rootTests,ite_true]
    constructor
    · intro blocks _ i j first a b
      have eq : i=headPos g large := Fin.ext first
      subst i
      by_cases zero : j.val=0
      · have same : j=headPos g large := Fin.ext zero
        rw [same]
        exact Nat.le_refl _
      · let u := get w.val (headPos g large) a
        let v := get w.val j b
        by_cases proper : u.val≤v.val
        · exact proper
        · have descending : (v,u)∈PermutationMatrix.pairs g.n := (PermutationMatrix.mem_pairs _ _ _).mpr (by omega)
          let k : {i : Fin g.n // 1≤i.val} := ⟨j,by omega⟩
          have member : [real g true (headPos g large) u,real g true j v] ∈
              (positions g.n (fun i => 1≤i.val)).flatMap (fun i => (PermutationMatrix.pairs g.n).map
                (fun (b,a) => [real g true (headPos g large) a,real g true i.val b])) :=
            List.mem_flatMap.mpr ⟨k,listed k,List.mem_map.mpr ⟨(v,u),descending,rfl⟩⟩
          exact False.elim (blocks _ member ((rejects_real g true w _ _ _ _).mpr ⟨matches_real w _ a,matches_real w _ b⟩))
    · intro root row member yes
      obtain ⟨i,_,found⟩ := List.mem_flatMap.mp member
      obtain ⟨⟨b,a⟩,ordered,rfl⟩ := List.mem_map.mp found
      have ⟨u,v⟩ := (rejects_real g true w _ _ _ _).mp yes
      have near := root trivial (headPos g large) i.val rfl (live_of_match _ _ u) (live_of_match _ _ v)
      rw [u,v] at near
      have far := (PermutationMatrix.mem_pairs g.n b a).mp ordered
      exact Nat.not_lt_of_ge near far

theorem terminal_minimum (g : WalkWords.Instance) (cyclic : Bool) (w : StructuralWord g cyclic)
    (fits : minimum g cyclic≤g.n) (j : Fin g.n) (atEnd : Terminal w.val j) : minimum g cyclic≤j.val+1 := by
  by_cases early : j.val+1<minimum g cyclic
  · let next : Fin g.n := ⟨j.val+1,by omega⟩
    exact False.elim (atEnd.2 next rfl (w.property next early))
  · omega

theorem ending_family (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) (w : StructuralWord g cyclic) :
    Excludes w (endings g cyclic large) ↔ ∀ i : {j // eligible g cyclic j},
      Excludes w (reversal g cyclic large i) ∧ Excludes w (closing g cyclic large i) := by
  constructor
  · intro rows i
    apply (excludes_append w _ _).mp
    intro r belongs
    exact rows r (List.mem_flatMap.mpr ⟨i,listed i,belongs⟩)
  · intro rows r belongs
    obtain ⟨i,_,member⟩ := List.mem_flatMap.mp belongs
    exact (excludes_append w _ _).mpr (rows i) r member

theorem matches_end (g : WalkWords.Instance) (cyclic : Bool) (w : StructuralWord g cyclic)
    (i j a b : Fin g.n) (eligible : eligible g cyclic j) :
    TrueAll w ([real g cyclic i a,real g cyclic j b]++tailTest g cyclic j eligible) ↔
      w.val i=a.castSucc ∧ w.val j=b.castSucc ∧ Terminal w.val j := by
  rw [true_two,read_real,read_real,tail_iff]
  constructor
  · rintro ⟨ca,cb,tail⟩
    exact ⟨ca,cb,live_of_match j b cb,tail⟩
  · rintro ⟨ca,cb,tail⟩
    exact ⟨ca,cb,tail.2⟩

theorem reversal_check (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) (w : StructuralWord g cyclic)
    (fits : minimum g cyclic≤g.n) (simple : Simple w) :
    (∀ i,Excludes w (reversal g cyclic large i)) ↔
      ∀ i j,i.val=first cyclic → Terminal w.val j → orientationLength cyclic≤j.val+1 →
        Present w.val i → (w.val i).val<(w.val j).val := by
  constructor
  · intro blocks i j first terminal enough now
    have same : i=firstPos g cyclic large := Fin.ext first
    subst i
    let a := get w.val (firstPos g cyclic large) now
    let b := get w.val j terminal.1
    by_cases acceptable : a.val<b.val
    · exact acceptable
    · have before : (firstPos g cyclic large).val<j.val := by
        change WalkWords.first cyclic<j.val
        cases cyclic <;> simp only [WalkWords.first,orientationLength,ite_true,Bool.false_eq_true,ite_false] at enough ⊢ <;> omega
      have ne : a.val≠b.val := fun eq => simple _ _ before now terminal.1
        (by apply Fin.ext; exact eq)
      let endAt : {j // eligible g cyclic j} := ⟨j,terminal_minimum g cyclic w fits j terminal,enough⟩
      have backwards : (b,a)∈PermutationMatrix.pairs g.n := (PermutationMatrix.mem_pairs _ _ _).mpr (by omega)
      let job := [real g cyclic (firstPos g cyclic large) a,real g cyclic j b]++tailTest g cyclic j endAt.property
      have member : job∈reversal g cyclic large endAt := List.mem_map.mpr ⟨(b,a),backwards,rfl⟩
      exact False.elim (blocks endAt job member ((matches_end g cyclic w _ _ _ _ _).mpr
        ⟨matches_real w _ now,matches_real w _ terminal.1,terminal⟩))
  · intro order i row member live
    obtain ⟨⟨b,a⟩,wrong,rfl⟩ := List.mem_map.mp member
    have ⟨x,y,endAt⟩ := (matches_end g cyclic w _ _ _ _ _).mp live
    have good := order (firstPos g cyclic large) i.val rfl endAt i.property.2 (live_of_match _ _ x)
    rw [x,y] at good
    have bad := (PermutationMatrix.mem_pairs _ _ _).mp wrong
    exact Nat.lt_asymm good bad

theorem closing_check (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) (w : StructuralWord g cyclic)
    (fits : minimum g cyclic≤g.n) (simple : Simple w) :
    (∀ i,Excludes w (closing g cyclic large i)) ↔
      (cyclic=true → ∀ i j,i.val=0 → (endAt : Terminal w.val j) → (a : Present w.val i) →
        g.adjacent (get w.val j endAt.1) (get w.val i a)=true) := by
  cases cyclic with
  | false => simp [closing,Excludes]
  | true =>
    simp only [closing,ite_true]
    constructor
    · intro blocks _ i j first terminal now
      have same : i=headPos g large := Fin.ext first
      subst i
      let a := get w.val (headPos g large) now
      let b := get w.val j terminal.1
      have minLen := terminal_minimum g true w fits j terminal
      have enough : 3≤j.val+1 := Nat.le_trans (Nat.le_max_left _ _) minLen
      have diff : a≠b := fun eq => simple _ _ (by change 0<j.val; omega) now terminal.1
        ((matches_real w _ now).trans ((congrArg Fin.castSucc eq).trans (matches_real w _ terminal.1).symm))
      cases edge : g.adjacent b a with
      | true => rfl
      | false =>
        let endAt : {j // eligible g true j} := ⟨j,minLen,enough⟩
        have missing : (a,b)∈HamiltonianMatrix.forbidden (fun a b => g.adjacent b a) :=
          (HamiltonianMatrix.mem_forbidden _ _ _).mpr ⟨diff,edge⟩
        let job := [real g true (headPos g large) a,real g true j b]++tailTest g true j endAt.property
        have member : job∈(HamiltonianMatrix.forbidden (fun a b => g.adjacent b a)).map (fun (a,b) =>
            [real g true (headPos g large) a,real g true j b]++tailTest g true j endAt.property) :=
          List.mem_map.mpr ⟨(a,b),missing,rfl⟩
        exact False.elim (blocks endAt job member ((matches_end g true w _ _ _ _ _).mpr
          ⟨matches_real w _ now,matches_real w _ terminal.1,terminal⟩))
    · intro closes i row member yes
      obtain ⟨⟨a,b⟩,missing,rfl⟩ := List.mem_map.mp member
      have ⟨x,y,atEnd⟩ := (matches_end g true w _ _ _ _ _).mp yes
      have edge := closes trivial (headPos g large) i.val rfl atEnd (live_of_match _ _ x)
      have closeAt : get w.val i.val atEnd.1=b := Fin.ext (congrArg (fun t : Fin (g.n+1) => t.val) y)
      rw [closeAt,get_of_match _ _ x,((HamiltonianMatrix.mem_forbidden _ _ _).mp missing).2] at edge
      contradiction

theorem check (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) (fits : minimum g cyclic≤g.n)
    (w : StructuralWord g cyclic) :
    evaluate .cnf (assertions g cyclic large) ((bits g cyclic).encode w).val=true ↔
      NoGap w.val ∧ PaddedRules g cyclic w.val := by
  rw [assertions_check,tests,excludes_append,excludes_append,excludes_append,excludes_append,
    suffix_check,repeat_check,root_check,ending_family]
  constructor
  · rintro ⟨⟨⟨⟨suffix,simple⟩,step⟩,root⟩,ends⟩
    exact ⟨suffix,⟨simple,(step_check g cyclic w simple).mp step,
      (reversal_check g cyclic large w fits simple).mp (fun i => (ends i).1),root,
      (closing_check g cyclic large w fits simple).mp (fun i => (ends i).2)⟩⟩
  · rintro ⟨suffix,p⟩
    exact ⟨⟨⟨⟨suffix,p.simple⟩,(step_check g cyclic w p.simple).mpr p.steps⟩,p.root⟩,
      fun i => ⟨(reversal_check g cyclic large w fits p.simple).mpr p.order i,
        (closing_check g cyclic large w fits p.simple).mpr p.close i⟩⟩

end NPFormal.WalkClauseSemantics
