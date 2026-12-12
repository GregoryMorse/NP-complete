import WeightedCutExpansion
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatCutUnits
open IntegerSums HardPathCuts HardPathGraph

def allUnits (p : CNF) : Bool := p.clauses.all (fun c => c.length==1)

def mentions (p : CNF) (positive : Bool) (i : Fin p.n) : Bool :=
  p.clauses.any (fun c => match c with
    | [l] => (l.index==i && l.positive==positive)
    | _ => false)

def indices (p : CNF) (positive : Bool) : List (Fin p.n) :=
  (List.finRange p.n).filter (mentions p positive)

theorem mentions_spec (p : CNF) (positive : Bool) (i : Fin p.n) :
    mentions p positive i=true ↔ [(⟨i,positive⟩ : Literal p.n)]∈p.clauses := by
  constructor
  · intro yes
    obtain ⟨clause,member,found⟩ := List.any_eq_true.mp yes
    cases clause with
    | nil => contradiction
    | cons l rest =>
      cases rest with
      | cons a rest => contradiction
      | nil =>
        have h : l.index=i ∧ l.positive=positive := by simpa using found
        have same : l=(⟨i,positive⟩ : Literal p.n) := by cases l; simp_all
        simpa [same] using member
  · intro member
    exact List.any_eq_true.mpr ⟨_,member,by simp⟩

theorem indices_spec (p : CNF) (positive : Bool) (i : Fin p.n) :
    i∈indices p positive ↔ [(⟨i,positive⟩ : Literal p.n)]∈p.clauses := by
  simp [indices,mentions_spec]

def conflict (p : CNF) : Bool :=
  (List.finRange p.n).any (fun i => mentions p true i && mentions p false i)

theorem unit_satisfied (p : CNF) (units : allUnits p=true) (w : Fin p.n → Bool) :
    p.Satisfied w ↔ (∀ i∈indices p true,w i=true) ∧ (∀ i∈indices p false,w i=false) := by
  rw [PalomarBridge.satisfied_iff_all]
  constructor
  · intro sat
    refine ⟨fun i h => ?_,fun i h => ?_⟩
    · have good := List.all_eq_true.mp sat _ ((indices_spec p true i).mp h)
      simpa [Literal.eval] using good
    · have good := List.all_eq_true.mp sat _ ((indices_spec p false i).mp h)
      simpa [Literal.eval] using good
  · intro ⟨pos,neg⟩
    apply List.all_eq_true.mpr
    intro clause member
    have one : clause.length=1 := by
      simpa using List.all_eq_true.mp units clause member
    cases clause with
    | nil => simp at one
    | cons lit tail =>
      have empty : tail=[] := by simpa using one
      subst tail
      obtain ⟨i,b⟩ := lit
      cases b
      · have val := neg i ((indices_spec p false i).mpr member)
        simp [Literal.eval,val]
      · have val := pos i ((indices_spec p true i).mpr member)
        simp [Literal.eval,val]

theorem conflict_no_witness (p : CNF) (units : allUnits p=true) (bad : conflict p=true) (w : Solutions satProblem p) :
    False := by
  obtain ⟨i,_,hit⟩ := List.any_eq_true.mp bad
  have pair := Bool.and_eq_true_iff.mp hit
  obtain ⟨pos,neg⟩ := (unit_satisfied p units w.val).mp w.property
  have left := pos i ((indices_spec p true i).mpr ((mentions_spec p true i).mp pair.1))
  have right := neg i ((indices_spec p false i).mpr ((mentions_spec p false i).mp pair.2))
  rw [left] at right
  contradiction

abbrev dimension (p : CNF) := p.n+1+(indices p false).length

def sourceIndex (p : CNF) (i : Fin p.n) : Fin (dimension p) := Fin.castAdd (indices p false).length i.succ

def middle (p : CNF) (i : Fin (indices p false).length) : Fin (dimension p) := Fin.natAdd (p.n+1) i

def positiveEdge (p : CNF) (i : Fin p.n) : CutBridge.Edge (dimension p) :=
  ⟨0,sourceIndex p i,by change 0<i.val+1; omega⟩

def startEdge (p : CNF) (i : Fin (indices p false).length) : CutBridge.Edge (dimension p) :=
  ⟨0,middle p i,by change 0<p.n+1+i.val; omega⟩

def terminalEdge (p : CNF) (i : Fin (indices p false).length) : CutBridge.Edge (dimension p) :=
  ⟨sourceIndex p ((indices p false).get i),middle p i,by
    have fit := ((indices p false).get i).isLt
    change ((indices p false).get i).val+1<p.n+1+i.val
    omega⟩

def edges (p : CNF) : List (CutBridge.Edge (dimension p)) :=
  (indices p true).map (positiveEdge p) ++
    (List.finRange (indices p false).length).flatMap (fun i => [startEdge p i,terminalEdge p i])

def output (p : CNF) : CutBridge.Instance :=
  ⟨dimension p,(edges p).mergeSort WeightedCutExpansion.earlier,(edges p).length⟩

def original (p : CNF) (w : Fin (dimension p) → Bool) : Fin p.n → Bool := fun i => w (sourceIndex p i)

def extend (p : CNF) (w : Fin p.n → Bool) : Fin (dimension p) → Bool :=
  Fin.addCases (motive:=fun _ => Bool) (QuboSignedCut.lift w) (fun _ => true)

@[simp] theorem extend_original (p : CNF) (w : Fin p.n → Bool) (i : Fin p.n) :
    extend p w (sourceIndex p i)=w i := by simp [extend,sourceIndex]

@[simp] theorem extend_middle (p : CNF) (w : Fin p.n → Bool) (i : Fin (indices p false).length) :
    extend p w (middle p i)=true := by simp [extend,middle]

@[simp] theorem extend_anchor (p : CNF) (w : Fin p.n → Bool) : extend p w 0=false := by
  change extend p w (Fin.castAdd (indices p false).length (0 : Fin (p.n+1)))=false
  simp [extend]

theorem score_output (p : CNF) (w : Fin (dimension p) → Bool) :
    CutBridge.score (CutBridge.cutBits (output p) w)=edgeScore (edges p) w := by
  let es := (edges p).mergeSort WeightedCutExpansion.earlier
  change total (List.finRange es.length) (fun i => (fun e : CutBridge.Edge (dimension p) =>
    link (w e.first) (w e.second)) (es.get i))=_
  erw [QuadraticNormalize.total_get es (fun e => link (w e.first) (w e.second))]
  exact WeightedCutExpansion.perm_score _ _ (List.mergeSort_perm _ _) w

theorem all_edges_iff (p : CNF) (w : Fin (dimension p) → Bool) :
    CutBridge.accepts (output p) w ↔ w 0=false ∧ ∀ e∈edges p,CutRows.cut (w e.first) (w e.second)=true := by
  have positive : 0<dimension p := by change 0<p.n+1+(indices p false).length; omega
  have anchor : CutBridge.firstFalse (dimension p) w ↔ w 0=false := by
    rw [CutBridge.firstFalse,dite_eq_left positive]
    rfl
  have cap := capped_total (edges p) (fun e => link (w e.first) (w e.second)) 1
    (fun e _ => link_upper (w e.first) (w e.second))
  simp only [Int.mul_one] at cap
  have capBound : edgeScore (edges p) w≤(edges p).length := cap.1
  change (CutBridge.firstFalse (dimension p) w ∧
      (edges p).length≤CutBridge.score (CutBridge.cutBits (output p) w)) ↔ _
  rw [anchor,score_output]
  constructor
  · rintro ⟨pin,hit⟩
    refine ⟨pin,fun e he => ?_⟩
    have one := cap.2.mp (show edgeScore (edges p) w=(edges p).length by omega) e he
    cases value : CutRows.cut (w e.first) (w e.second) <;> simp [link,value,bit] at one ⊢
  · intro ⟨pin,hit⟩
    have full := cap.2.mpr (fun e he => by simp [link,hit e he,bit])
    exact ⟨pin,by change edgeScore (edges p) w = _ at full; omega⟩

theorem middle_true (p : CNF) (w : Fin (dimension p) → Bool) (good : CutBridge.accepts (output p) w)
    (i : Fin (indices p false).length) : w (middle p i)=true := by
  obtain ⟨pin,hit⟩ := (all_edges_iff p w).mp good
  have found := hit (startEdge p i) (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange _,List.mem_cons_self⟩))
  simpa [startEdge,pin,CutRows.cut] using found

theorem extend_valid (p : CNF) (units : allUnits p=true) (w : Fin p.n → Bool) (sat : p.Satisfied w) :
    CutBridge.accepts (output p) (extend p w) := by
  obtain ⟨positive,negative⟩ := (unit_satisfied p units w).mp sat
  apply (all_edges_iff p _).mpr
  refine ⟨extend_anchor p w,fun e he => ?_⟩
  rcases List.mem_append.mp he with pos|neg
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp pos
    simp [positiveEdge,CutRows.cut,positive i hi]
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp neg
    rcases List.mem_cons.mp hi with rfl|later
    · simp [startEdge,CutRows.cut]
    · obtain rfl := List.mem_singleton.mp later
      simp [terminalEdge,CutRows.cut]
      exact negative _ (List.get_mem _ _)

theorem decode_valid (p : CNF) (units : allUnits p=true) (w : Fin (dimension p) → Bool)
    (good : CutBridge.accepts (output p) w) : p.Satisfied (original p w) := by
  have h := (all_edges_iff p w).mp good
  apply (unit_satisfied p units _).mpr
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · have cut := h.2 (positiveEdge p i) (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    simpa [positiveEdge,original,h.1,CutRows.cut] using cut
  · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
    have present : terminalEdge p j∈edges p := List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨j,List.mem_finRange _,by simp⟩)
    have cut := h.2 _ present
    simpa [terminalEdge,original,middle_true p w good j,CutRows.cut] using cut

theorem restore (p : CNF) (w : Fin (dimension p) → Bool) (good : CutBridge.accepts (output p) w) :
    extend p (original p w)=w := by
  funext j
  refine Fin.addCases (motive:=fun j => extend p (original p w) j=w j) (m:=p.n+1)
    (n:=(indices p false).length) ?_ ?_ j
  · intro i
    refine Fin.cases (motive:=fun i => extend p (original p w) (Fin.castAdd _ i)=w (Fin.castAdd _ i)) ?_ ?_ i
    · change extend p (original p w) 0=w 0
      rw [extend_anchor,((all_edges_iff p w).mp good).1]
    · intro k
      exact extend_original p (original p w) k
  · intro i
    rw [← show middle p i=Fin.natAdd (p.n+1) i from rfl,extend_middle,middle_true p w good]

def witnesses (p : CNF) (units : allUnits p=true) :
    WitnessEquiv (Solutions satProblem p) (Solutions CutBridge.problem (output p)) where
  encode w := ⟨extend p w.val,extend_valid p units w.val w.property⟩
  decode w := ⟨original p w.val,decode_valid p units w.val w.property⟩
  decode_encode w := Subtype.ext (funext fun i => extend_original p w.val i)
  encode_decode w := Subtype.ext (restore p w.val w.property)

theorem sizes (p : CNF) :
    (output p).n=p.n+1+(indices p false).length ∧
      (output p).edges.length=(indices p true).length+2*(indices p false).length ∧
      (output p).threshold=(output p).edges.length := by
  have count : ∀ xs : List (Fin (indices p false).length),
      (xs.flatMap (fun i => [startEdge p i,terminalEdge p i])).length=2*xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  have length := (List.mergeSort_perm (edges p) WeightedCutExpansion.earlier).length_eq
  simp [output,length,edges,count]

end NPFormal.SatCutUnits
