import PortNumberedCodec
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortGraph

abbrev Edge {r : Nat} (width : Fin r → Nat) (m : Nat) := Vertex width m × Vertex width m

instance instDecidableBypass {d : Nat} (pos : Fin d → Bool) (x y : Nat) : Decidable (bypass pos x y) :=
  inferInstanceAs (Decidable (∃ i, (entry pos i).val=x ∧ (leave pos i).val=y))

def forwardPairs (k : Nat) : List (Fin (k+1) × Fin (k+1)) :=
  (List.finRange k).map (fun i => (i.castSucc,i.succ))

theorem forwardPairs_iff {k : Nat} (a b : Fin (k+1)) :
    (a,b) ∈ forwardPairs k ↔ a.val+1=b.val := by
  constructor
  · intro there
    obtain ⟨i,_,same⟩ := List.mem_map.mp there
    have left := congrArg (fun p : Fin (k+1) × Fin (k+1) => p.1.val) same
    have right := congrArg (fun p : Fin (k+1) × Fin (k+1) => p.2.val) same
    simp only [Fin.val_castSucc,Fin.val_succ] at left right
    omega
  · intro same
    let i : Fin k := ⟨a.val,by have := b.isLt; omega⟩
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,Prod.ext (Fin.ext rfl) (Fin.ext same)⟩

def linePairs (k : Nat) : List (Fin (k+1) × Fin (k+1)) :=
  forwardPairs k ++ (forwardPairs k).map Prod.swap

theorem linePairs_iff {k : Nat} (a b : Fin (k+1)) :
    (a,b) ∈ linePairs k ↔ adjacentOffsets a.val b.val := by
  simp only [linePairs,List.mem_append,forwardPairs_iff]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · intro listed
    obtain ⟨e,member,seen⟩ := List.mem_map.mp listed
    have other : e=(b,a) := Prod.ext (congrArg Prod.snd seen) (congrArg Prod.fst seen)
    rw [other] at member
    exact (forwardPairs_iff b a).mp member
  · intro next
    exact List.mem_map.mpr ⟨(b,a),(forwardPairs_iff b a).mpr next,rfl⟩

def rowEdges {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool) (j : Fin r) :
    List (Edge width m) :=
  let base := linePairs (3*width j+1)
  let kept := base.filter (fun (a,b) => !mandatory || !decide (bypass (t.positive j) a.val b.val))
  kept.map (fun (a,b) => (.row j a,.row j b))

def endpointEdges {r m : Nat} {width : Fin r → Nat} (j : Fin r) : List (Edge width m) :=
  [(.spine j.castSucc,.row j (left _)),(.spine j.castSucc,.row j (right _)),
   (.row j (left _),.spine j.succ),(.row j (right _),.spine j.succ)]

def visitEdges {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (j : Fin r) : List (Edge width m) :=
  (List.finRange (width j)).flatMap fun i =>
    [(.row j (entry (t.positive j) i),.clause (t.owner j i)),
     (.clause (t.owner j i),.row j (leave (t.positive j) i))]

def emit {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool) : List (Edge width m) :=
  (.spine (Fin.last r),.spine 0) ::
    (List.finRange r).flatMap (fun j => rowEdges t mandatory j ++ endpointEdges j ++ visitEdges t j)

theorem line_test {d : Nat} (pos : Fin d → Bool) (mandatory : Bool) (u v : Fin (rowSize d)) :
    (!mandatory || !decide (bypass pos u.val v.val))=true ↔
      (mandatory=true → ¬bypass pos u.val v.val) := by
  cases mandatory <;> simp

theorem row_mem {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool)
    (j : Fin r) (u v : Vertex width m) :
    (u,v) ∈ rowEdges t mandatory j ↔
      ∃ (a b : Fin (rowSize (width j))),u=.row j a ∧ v=.row j b ∧ line mandatory (t.positive j) a.val b.val := by
  constructor
  · intro listed
    obtain ⟨⟨a,b⟩,source,label⟩ := List.mem_map.mp listed
    obtain ⟨near,removed⟩ := List.mem_filter.mp source
    exact ⟨a,b,(congrArg Prod.fst label).symm,(congrArg Prod.snd label).symm,
      (linePairs_iff a b).mp near,(line_test _ _ a b).mp removed⟩
  · rintro ⟨a,b,rfl,rfl,near,removed⟩
    exact List.mem_map.mpr ⟨(a,b),List.mem_filter.mpr
      ⟨(linePairs_iff a b).mpr near,(line_test _ _ a b).mpr removed⟩,rfl⟩

theorem row_arcs {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool)
    (u v : Vertex width m) :
    (u,v) ∈ emit t mandatory ↔ Arc t mandatory u v := by
  simp only [emit,List.mem_cons,List.mem_flatMap,List.mem_finRange,true_and,List.mem_append,row_mem]
  cases u <;> cases v <;> simp only [Arc,Prod.mk.injEq,reduceCtorEq, false_and,and_false, false_or,or_false,
    endpointEdges,visitEdges,List.mem_cons,List.mem_flatMap,List.mem_finRange,true_and,List.not_mem_nil,
    PortGraph.Vertex.spine.injEq,PortGraph.Vertex.clause.injEq,exists_false]
  case spine.row s j x =>
    constructor
    · rintro ⟨k,(⟨e,eb⟩|⟨e,eb⟩)⟩
      · have rowEq : j=k := (PortGraph.Vertex.row.inj eb).1
        subst k
        exact ⟨e,Or.inl (eq_of_heq (PortGraph.Vertex.row.inj eb).2)⟩
      · have rowEq : j=k := (PortGraph.Vertex.row.inj eb).1
        subst k
        exact ⟨e,Or.inr (eq_of_heq (PortGraph.Vertex.row.inj eb).2)⟩
    · rintro ⟨e,h|h⟩
      · exact ⟨j,Or.inl ⟨e,congrArg _ h⟩⟩
      · exact ⟨j,Or.inr ⟨e,congrArg _ h⟩⟩
  case row.spine j x s =>
    constructor
    · rintro ⟨k,(⟨eb,e⟩|⟨eb,e⟩)⟩
      · have rowEq : j=k := (PortGraph.Vertex.row.inj eb).1
        subst k
        exact ⟨e,Or.inl (eq_of_heq (PortGraph.Vertex.row.inj eb).2)⟩
      · have rowEq : j=k := (PortGraph.Vertex.row.inj eb).1
        subst k
        exact ⟨e,Or.inr (eq_of_heq (PortGraph.Vertex.row.inj eb).2)⟩
    · rintro ⟨e,h|h⟩
      · exact ⟨j,Or.inl ⟨congrArg _ h,e⟩⟩
      · exact ⟨j,Or.inr ⟨congrArg _ h,e⟩⟩
  case row.row j x k y =>
    constructor
    · rintro ⟨p,a,b,first,second,edge⟩
      have same : j=p := (PortGraph.Vertex.row.inj first).1
      have other : k=p := (PortGraph.Vertex.row.inj second).1
      subst p k
      exact ⟨rfl,(eq_of_heq (PortGraph.Vertex.row.inj first).2).symm ▸
        (eq_of_heq (PortGraph.Vertex.row.inj second).2).symm ▸ edge⟩
    · rintro ⟨rfl,edge⟩
      exact ⟨j,x,y,rfl,rfl,edge⟩
  case row.clause j x c =>
    constructor
    · rintro ⟨k,i,same,owner⟩
      have rowEq : j=k := (PortGraph.Vertex.row.inj same).1
      subst k
      exact ⟨i,eq_of_heq (PortGraph.Vertex.row.inj same).2,owner.symm⟩
    · rintro ⟨i,same,owner⟩
      exact ⟨j,i,congrArg (Vertex.row j) same,owner.symm⟩
  case clause.row c j x =>
    constructor
    · rintro ⟨k,i,owner,same⟩
      have rowEq : j=k := (PortGraph.Vertex.row.inj same).1
      subst k
      exact ⟨i,eq_of_heq (PortGraph.Vertex.row.inj same).2,owner.symm⟩
    · rintro ⟨i,same,owner⟩
      exact ⟨j,i,owner.symm,congrArg (Vertex.row j) same⟩

def emitNumbered {ws : List Nat} {m : Nat} (live : ws≠[]) (t : Tape (PortNumbering.Width ws) m)
    (mandatory : Bool) : List (Fin (PortNumbering.Order ws m) × Fin (PortNumbering.Order ws m)) :=
  let e := PortNumbering.labelsEquiv ws m live
  (emit t mandatory).map (fun (u,v) => (e.encode u,e.encode v))

theorem emitNumbered_iff {ws : List Nat} {m : Nat} (live : ws≠[]) (t : Tape (PortNumbering.Width ws) m)
    (mandatory : Bool) (a b : Fin (PortNumbering.Order ws m)) :
    (a,b) ∈ emitNumbered live t mandatory ↔ PortNumbering.numbered live t mandatory a b=true := by
  let e := PortNumbering.labelsEquiv ws m live
  let u := e.decode a
  let v := e.decode b
  have aEq : a=e.encode u := (e.encode_decode a).symm
  have bEq : b=e.encode v := (e.encode_decode b).symm
  rw [aEq,bEq,PortNumbering.numbered_iff]
  constructor
  · intro edge
    obtain ⟨⟨x,y⟩,inside,same⟩ := List.mem_map.mp edge
    change (e.encode x,e.encode y)=(e.encode u,e.encode v) at same
    have first : x=u := by
      have result := congrArg e.decode (congrArg Prod.fst same)
      simpa only [e.decode_encode] using result
    have second : y=v := by
      have result := congrArg e.decode (congrArg Prod.snd same)
      simpa only [e.decode_encode] using result
    rw [first,second] at inside
    exact (row_arcs t mandatory u v).mp inside
  · intro arc
    exact List.mem_map.mpr ⟨(u,v),(row_arcs t mandatory u v).mpr arc,rfl⟩

end NPFormal.PortGraph
