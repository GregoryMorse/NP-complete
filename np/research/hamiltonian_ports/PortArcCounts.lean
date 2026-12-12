import PortArcEmission
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortGraph

theorem forwardPairs_nodup (k : Nat) : (forwardPairs k).Nodup := by
  refine (List.nodup_finRange k).map _ ?_
  intro i j different eq
  exact different (Fin.ext (congrArg (fun z : Fin (k+1) × Fin (k+1) => z.1.val) eq))

theorem linePairs_nodup (k : Nat) : (linePairs k).Nodup := by
  change (forwardPairs k ++ (forwardPairs k).map Prod.swap).Pairwise (· ≠ ·)
  rw [List.pairwise_append]
  refine ⟨forwardPairs_nodup k,(forwardPairs_nodup k).map _ ?_,?_⟩
  · intro a b different eq
    exact different (Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq))
  · rintro ⟨a,b⟩ first y second eq
    subst y
    obtain ⟨⟨c,d⟩,back,seen⟩ := List.mem_map.mp second
    have ab := (forwardPairs_iff a b).mp first
    have cd := (forwardPairs_iff c d).mp back
    have firstVal : d.val=a.val := congrArg (fun z : Fin (k+1) × Fin (k+1) => z.1.val) seen
    have secondVal : c.val=b.val := congrArg (fun z : Fin (k+1) × Fin (k+1) => z.2.val) seen
    omega

theorem linePairs_length (k : Nat) : (linePairs k).length=2*k := by
  simp only [linePairs,forwardPairs,List.length_append,List.length_map,List.length_finRange]
  omega

def bypassPairs {d : Nat} (positive : Fin d → Bool) : List (Fin (rowSize d) × Fin (rowSize d)) :=
  (List.finRange d).map (fun i => (entry positive i,leave positive i))

theorem bypassPairs_nodup {d : Nat} (positive : Fin d → Bool) : (bypassPairs positive).Nodup := by
  refine (List.nodup_finRange d).map _ ?_
  intro i j different eq
  exact different (entry_injective positive (congrArg Prod.fst eq))

theorem bypassPairs_iff {d : Nat} (positive : Fin d → Bool) (x y : Fin (rowSize d)) :
    (x,y) ∈ bypassPairs positive ↔ bypass positive x.val y.val := by
  constructor
  · intro inside
    obtain ⟨i,_,same⟩ := List.mem_map.mp inside
    exact ⟨i,congrArg (fun z => z.1.val) same,congrArg (fun z => z.2.val) same⟩
  · rintro ⟨i,a,b⟩
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,Prod.ext (Fin.ext a) (Fin.ext b)⟩

theorem bypassPairs_subset {d : Nat} (positive : Fin d → Bool) :
    ∀ edge ∈ bypassPairs positive, edge ∈ linePairs (3*d+1) := by
  intro edge member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  apply (linePairs_iff (entry positive i) (leave positive i)).mpr
  cases p : positive i
  · exact Or.inr (by simp [entry,leave,portA,portB,p,Nat.add_assoc])
  · exact Or.inl (by simp [entry,leave,portA,portB,p,Nat.add_assoc])

theorem removed_pairs_length {d : Nat} (positive : Fin d → Bool) :
    ((linePairs (3*d+1)).filter (fun (x,y) => decide (bypass positive x.val y.val))).length=d := by
  let base : List (Fin (rowSize d) × Fin (rowSize d)) := linePairs (3*d+1)
  let removed := base.filter (fun (x,y) => decide (bypass positive x.val y.val))
  have size : (bypassPairs positive).length=d := by simp [bypassPairs]
  have equal (e : Fin (rowSize d) × Fin (rowSize d)) : e ∈ removed ↔ e ∈ bypassPairs positive := by
    rcases e with ⟨a,b⟩
    rw [bypassPairs_iff]
    exact ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,
      fun h => List.mem_filter.mpr ⟨bypassPairs_subset positive _ ((bypassPairs_iff _ _ _).mpr h),decide_eq_true h⟩⟩
  have lo := (bypassPairs_nodup positive).length_le_of_subset (fun e h => (equal e).mpr h)
  have unique : removed.Nodup := (linePairs_nodup (3*d+1)).filter _
  have hi := unique.length_le_of_subset (fun e h => (equal e).mp h)
  exact Nat.le_antisymm (Nat.le_trans hi (Nat.le_of_eq size)) (Nat.le_trans (Nat.le_of_eq size.symm) lo)

theorem rowEdges_length {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool) (j : Fin r) :
    (rowEdges t mandatory j).length=(if mandatory then 5 else 6)*width j+2 := by
  let d := width j
  let pred : Fin (rowSize d) × Fin (rowSize d) → Bool :=
    fun (x,y) => decide (bypass (t.positive j) x.val y.val)
  let base : List (Fin (rowSize d) × Fin (rowSize d)) := linePairs (3*d+1)
  have count : base.length=(base.filter pred).length+(base.filter (fun e => !pred e)).length := by
    simpa only [List.countP_eq_length_filter,decide_not,Bool.decide_eq_true] using
      List.length_eq_countP_add_countP pred (l:=base)
  have removed := removed_pairs_length (t.positive j)
  have length : base.length=2*(3*d+1) := linePairs_length _
  change (base.filter pred).length=d at removed
  rw [removed,length] at count
  cases mandatory
  · simp only [rowEdges,Bool.not_false,Bool.true_or,List.length_map,Bool.false_eq_true,ite_false]
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
    change base.length=6*d+2
    rw [length]
    omega
  · simp only [rowEdges,List.length_map,Bool.not_true,Bool.false_or,ite_true]
    change (base.filter (fun e => !pred e)).length=5*d+2
    omega

theorem visitEdges_length {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (j : Fin r) :
    (visitEdges t j).length=2*width j := by
  have allLength {d : Nat} (xs : List (Fin d)) (block : Fin d → List (Edge width m))
      (size : ∀ i,(block i).length=2) : (xs.flatMap block).length=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons h tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,size,ih]
      omega
  unfold visitEdges
  rw [allLength _ _ (by intro i; rfl),List.length_finRange]

theorem emit_length {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool) :
    (emit t mandatory).length =
      6*r+(if mandatory then 7 else 8)*((List.finRange r).map width).sum+1 := by
  let scale := if mandatory then 7 else 8
  let blocks := fun j => rowEdges t mandatory j ++ endpointEdges j ++ visitEdges t j
  have size (j : Fin r) : (blocks j).length=6+scale*width j := by
    change (rowEdges t mandatory j ++ endpointEdges j ++ visitEdges t j).length=_
    simp only [List.length_append,rowEdges_length,visitEdges_length,endpointEdges,List.length_cons,List.length_nil]
    cases mandatory <;> change _=_ <;> simp only [scale,ite_true,Bool.false_eq_true,ite_false] <;> omega
  have count (rows : List (Fin r)) : (rows.flatMap blocks).length=6*rows.length+scale*(rows.map width).sum := by
    induction rows with
    | nil => simp
    | cons h tail ih =>
      simp only [List.flatMap_cons,List.length_append,size,List.length_cons,List.map_cons,List.sum_cons,ih,
        Nat.mul_add]
      omega
  change ((List.finRange r).flatMap blocks).length+1=6*r+scale*((List.finRange r).map width).sum+1
  rw [count,List.length_finRange]

private theorem rowEdges_nodup {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool) (j : Fin r) :
    (rowEdges t mandatory j).Nodup := by
  have unique : ((linePairs (3*width j+1)).filter (fun (x,y) =>
    !mandatory || !decide (bypass (t.positive j) x.val y.val))).Nodup := (linePairs_nodup _).filter _
  refine unique.map _ ?_
  rintro ⟨a,b⟩ ⟨x,y⟩ different eq
  exact different (Prod.ext (eq_of_heq (Vertex.row.inj (congrArg Prod.fst eq)).2)
    (eq_of_heq (Vertex.row.inj (congrArg Prod.snd eq)).2))

private theorem endpointEdges_nodup {r m : Nat} {width : Fin r → Nat} (j : Fin r) :
    (endpointEdges (m:=m) (width:=width) j).Nodup := by
  have different : left (width j)≠right (width j) := by
    intro same
    have compare := congrArg Fin.val same
    simp only [left,right] at compare
    omega
  simp [endpointEdges,different]

private theorem detours_nodup {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (j : Fin r)
    (indices : List (Fin (width j))) (unique : indices.Nodup) :
    (indices.flatMap fun i =>
      ([(Vertex.row j (entry (t.positive j) i),Vertex.clause (t.owner j i)),
        (Vertex.clause (t.owner j i),Vertex.row j (leave (t.positive j) i))] : List (Edge width m))).Nodup := by
  induction indices with
  | nil => exact List.nodup_nil
  | cons i rest ih =>
    have shape := List.nodup_cons.mp unique
    let rows (k : Fin (width j)) : List (Edge width m) :=
      [(Vertex.row j (entry (t.positive j) k),Vertex.clause (t.owner j k)),
       (Vertex.clause (t.owner j k),Vertex.row j (leave (t.positive j) k))]
    change ((i::rest).flatMap rows).Nodup
    rw [List.flatMap_cons]
    change (rows i ++ rest.flatMap rows).Pairwise (· ≠ ·)
    rw [List.pairwise_append]
    refine ⟨by simp [rows],ih shape.2,?_⟩
    intro a here b there eq
    subst b
    obtain ⟨k,listed,atK⟩ := List.mem_flatMap.mp there
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here atK
    rcases here with first|second <;> rcases atK with enter|exit
    · have h := (congrArg Prod.fst first).symm.trans (congrArg Prod.fst enter)
      have same := entry_injective (t.positive j) (eq_of_heq (Vertex.row.inj h).2)
      exact shape.1 (same.symm ▸ listed)
    · have h := (congrArg Prod.fst first).symm.trans (congrArg Prod.fst exit)
      cases h
    · have h := (congrArg Prod.fst second).symm.trans (congrArg Prod.fst enter)
      cases h
    · have h := (congrArg Prod.snd second).symm.trans (congrArg Prod.snd exit)
      have same := leave_injective (t.positive j) (eq_of_heq (Vertex.row.inj h).2)
      exact shape.1 (same.symm ▸ listed)

private def edgePart {r m : Nat} {width : Fin r → Nat} (e : Edge width m) : Nat :=
  match e with
  | (.row ..,.row ..) => 1
  | (.spine _,.spine _) => 0
  | (.spine _,.row ..) | (.row ..,.spine _) => 2
  | _ => 3

private def edgeRow {r m : Nat} {width : Fin r → Nat} (e : Edge width m) : Option (Fin r) :=
  match e with
  | (.row j _,_) | (_,.row j _) => some j
  | _ => none

private theorem rowEdge_tags {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool) (j : Fin r)
    (e : Edge width m) (here : e ∈ rowEdges t mandatory j) :
    edgePart e=1 ∧ edgeRow e=some j := by
  obtain ⟨a,b,left,right,_⟩ := (row_mem t mandatory j e.1 e.2).mp here
  have pair : e=(.row j a,.row j b) := Prod.ext left right
  rw [pair]
  exact ⟨rfl,rfl⟩

private theorem endpoint_tags {r m : Nat} {width : Fin r → Nat} (j : Fin r) (e : Edge width m)
    (here : e ∈ endpointEdges j) : edgePart e=2 ∧ edgeRow e=some j := by
  simp only [endpointEdges,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

private theorem detour_tags {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (j : Fin r)
    (e : Edge width m) (here : e ∈ visitEdges t j) : edgePart e=3 ∧ edgeRow e=some j := by
  obtain ⟨i,_,specific⟩ := List.mem_flatMap.mp here
  simp only [List.mem_cons,List.not_mem_nil,or_false] at specific
  rcases specific with rfl|rfl <;> exact ⟨rfl,rfl⟩

private theorem group_nodup {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool) (j : Fin r) :
    (rowEdges t mandatory j ++ endpointEdges j ++ visitEdges t j).Nodup := by
  change (rowEdges t mandatory j ++ endpointEdges j ++ visitEdges t j).Pairwise (· ≠ ·)
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨⟨rowEdges_nodup t mandatory j,endpointEdges_nodup j,?_⟩,
    detours_nodup t j _ (List.nodup_finRange _),?_⟩
  · intro a ha b hb same
    have opposed := (rowEdge_tags t mandatory j a ha).1.symm.trans ((congrArg edgePart same).trans (endpoint_tags j b hb).1)
    contradiction
  · intro a ha b hb same
    rcases List.mem_append.mp ha with line|endpoint
    · have opposed := (rowEdge_tags t mandatory j a line).1.symm.trans ((congrArg edgePart same).trans (detour_tags t j b hb).1)
      contradiction
    · have opposed := (endpoint_tags j a endpoint).1.symm.trans ((congrArg edgePart same).trans (detour_tags t j b hb).1)
      contradiction

theorem emit_nodup {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool) :
    (emit t mandatory).Nodup := by
  let block (j : Fin r) := rowEdges t mandatory j ++ endpointEdges j ++ visitEdges t j
  have owner (e : Edge width m) (j : Fin r) (member : e ∈ block j) : edgeRow e=some j := by
    rcases List.mem_append.mp member with prev|detour
    · rcases List.mem_append.mp prev with line|boundary
      · exact (rowEdge_tags t mandatory j e line).2
      · exact (endpoint_tags j e boundary).2
    · exact (detour_tags t j e detour).2
  have rest (rows : List (Fin r)) (unique : rows.Nodup) : (rows.flatMap block).Nodup := by
    induction rows with
    | nil => exact List.nodup_nil
    | cons h tail ih =>
      have shape := List.nodup_cons.mp unique
      change (block h ++ tail.flatMap block).Pairwise (· ≠ ·)
      rw [List.pairwise_append]
      refine ⟨group_nodup t mandatory h,ih shape.2,?_⟩
      intro a here b there eq
      subst b
      obtain ⟨k,atRow,inBlock⟩ := List.mem_flatMap.mp there
      have same := Option.some.inj ((owner a h here).symm.trans (owner a k inBlock))
      exact shape.1 (same.symm ▸ atRow)
  refine List.nodup_cons.mpr ⟨?_,rest _ (List.nodup_finRange r)⟩
  intro listed
  obtain ⟨j,_,inBlock⟩ := List.mem_flatMap.mp listed
  have distinct := owner (.spine (Fin.last r),.spine 0) j inBlock
  cases distinct

theorem emitNumbered_nodup {ws : List Nat} {m : Nat} (live : ws≠[]) (t : Tape (PortNumbering.Width ws) m)
    (mandatory : Bool) : (emitNumbered live t mandatory).Nodup := by
  let e := PortNumbering.labelsEquiv ws m live
  change ((emit t mandatory).map (fun (u,v) => (e.encode u,e.encode v))).Nodup
  refine (emit_nodup t mandatory).map _ ?_
  rintro ⟨a,b⟩ ⟨c,d⟩ different eq
  exact different (Prod.ext (e.encode_injective (congrArg Prod.fst eq)) (e.encode_injective (congrArg Prod.snd eq)))

theorem emitNumbered_size {ws : List Nat} {m : Nat} (live : ws≠[]) (t : Tape (PortNumbering.Width ws) m)
    (mandatory : Bool) :
    PortNumbering.Order ws m=3*ws.length+3*ws.sum+m+1 ∧
      (emitNumbered live t mandatory).length=6*ws.length+(if mandatory then 7 else 8)*ws.sum+1 := by
  have mapWidths : (List.finRange ws.length).map (PortNumbering.Width ws)=ws := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  constructor
  · have h := PortLabels.vertices ws m
    rw [PortLabels.labels_range,List.length_range] at h
    have shape := List.isEmpty_eq_false_iff.mpr live
    simpa only [PortNumbering.Order,shape,Bool.false_eq_true,ite_false] using h
  · rw [emitNumbered,List.length_map,emit_length,mapWidths]

end NPFormal.PortGraph
