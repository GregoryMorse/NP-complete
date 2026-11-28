import NPFormal.GraphMap.CompactEdgeBalance
import NPFormal.CSP.StarTupleBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CompactEdgeCapacities
open FiniteDomainTables CompactEdgeBalance OrientedEdgeCounts TableIncidence
open OrderedIncidenceCounts (sigmaEnumeration sigma_length image)

abbrev Label (p : Instance) := TableIncidence.labelType p

def labels (p : Instance) (i : Fin (order p)) : Enumeration (Label p i) :=
  (finEnumeration (GraphVertexCodec.capacities p i)).map
    (GraphVertexCodec.castTypes (GraphVertexCodec.capacities_type p i)).symm

theorem label_count (p : Instance) (i : Fin (order p)) :
    (labels p i).values.length=GraphVertexCodec.capacities p i := by
  simp [labels,Enumeration.map,finEnumeration]

def crossCapacity (p : Instance) : Nat :=
  ((PermutationMatrix.pairs (order p)).map (fun e =>
    GraphVertexCodec.capacities p e.1 * GraphVertexCodec.capacities p e.2)).sum

def crossPairs (p : Instance) : Enumeration (Orientation (@before p)) :=
  let blockPairs := FirstTrueStar.strictPairs (order p)
  let chosen := sigmaEnumeration blockPairs (fun e => (labels p e.val.1).product (labels p e.val.2))
  chosen.map {
    encode e := ⟨(⟨e.1.val.1,e.2.1⟩,⟨e.1.val.2,e.2.2⟩),e.1.property⟩
    decode e := ⟨⟨(e.val.1.1,e.val.2.1),e.property⟩,e.val.1.2,e.val.2.2⟩
    encode_decode _ := rfl
    decode_encode _ := rfl }

theorem ordered_count (p : Instance) : (ordered p).values.length=crossCapacity p := by
  rw [inventory_length (ordered p) (crossPairs p)]
  simp only [crossPairs,Enumeration.map,List.length_map,sigma_length,Enumeration.product_length,label_count]
  unfold crossCapacity
  simp only [FirstTrueStar.strictPairs,List.map_pmap,Function.comp_def,List.pmap_eq_map]

abbrev RequiredChoice (p : Instance) :=
  Σ t : Fin p.tables.length, (Σ c : Fin (p.tables.get t).scope.length,
    variableType p ((p.tables.get t).scope.get c)) × tableType p t

def requiredChoice (p : Instance) (w : RequiredChoice p) : Orientation (@CompactEdgeBalance.needed p) := by
  let t := w.1
  let v := (p.tables.get t).scope.get w.2.1.1
  exact ⟨(⟨variableId p v,OrderedIncidenceCounts.putVariable p v w.2.1.2⟩,
    ⟨tableId p t,OrderedIncidenceCounts.putTable p t w.2.2⟩),
    ⟨v,t,rfl,rfl,List.get_mem _ _⟩⟩

theorem choice_injective (p : Instance) (norm : HiddenTableLayout.Normalized p)
    (w x : RequiredChoice p) (eq : requiredChoice p w=requiredChoice p x) : w=x := by
  obtain ⟨t,⟨c,a⟩,r⟩ := w
  obtain ⟨u,⟨k,b⟩,q⟩ := x
  have tables : t=u := table_injective p (congrArg (fun z => z.val.2.1) eq)
  subst u
  have columns : c=k := by
    apply Fin.ext
    have same : (p.tables.get t).scope.get c=(p.tables.get t).scope.get k :=
      variable_injective p (congrArg (fun z => z.val.1.1) eq)
    exact ((norm (p.tables.get t) (List.get_mem _ _)).1).eq_of_getElem_eq c.isLt k.isLt same
  subst k
  let v := (p.tables.get t).scope.get c
  have var := congrArg (fun z => z.val.1) eq
  have tab := congrArg (fun z => z.val.2) eq
  change (⟨variableId p v,OrderedIncidenceCounts.putVariable p v a⟩ : Candidate p)=
    ⟨variableId p v,OrderedIncidenceCounts.putVariable p v b⟩ at var
  change (⟨tableId p t,OrderedIncidenceCounts.putTable p t r⟩ : Candidate p)=
    ⟨tableId p t,OrderedIncidenceCounts.putTable p t q⟩ at tab
  have reads := congrArg (readVariable p v) (eq_of_heq (Sigma.mk.inj var).2)
  have ranks := congrArg (readTable p t) (eq_of_heq (Sigma.mk.inj tab).2)
  have sameValue : a=b := (OrderedIncidenceCounts.read_put_var p v a).symm.trans
    (reads.trans (OrderedIncidenceCounts.read_put_var p v b))
  have sameRow : r=q := (OrderedIncidenceCounts.read_put_tab p t r).symm.trans
    (ranks.trans (OrderedIncidenceCounts.read_put_tab p t q))
  subst b q
  rfl

theorem choice_onto (p : Instance) (x : Orientation (@CompactEdgeBalance.needed p)) :
    ∃ w,requiredChoice p w=x := by
  rcases x with ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,⟨v,t,iv,jt,scope⟩⟩
  dsimp only at iv jt
  subst i j
  obtain ⟨c,whereVar⟩ := List.mem_iff_get.mp scope
  subst v
  let v := (p.tables.get t).scope.get c
  refine ⟨⟨t,⟨⟨c,readVariable p v a⟩,readTable p t b⟩⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
  · apply congrArg (Sigma.mk (variableId p v))
    apply OrderedIncidenceCounts.var_injective
    exact OrderedIncidenceCounts.read_put_var _ _ _
  · apply congrArg (Sigma.mk (tableId p t))
    apply OrderedIncidenceCounts.tab_injective
    exact OrderedIncidenceCounts.read_put_tab _ _ _

def columns (p : Instance) (t : Fin p.tables.length) :
    Enumeration (Σ c : Fin (p.tables.get t).scope.length,
      variableType p ((p.tables.get t).scope.get c)) :=
  sigmaEnumeration (finEnumeration (p.tables.get t).scope.length)
    (fun c => finEnumeration (p.domain ((p.tables.get t).scope.get c)).length)

def rows (p : Instance) (t : Fin p.tables.length) : Enumeration (tableType p t) :=
  finEnumeration (p.tables.get t).tuples.length

def requiredChoices (p : Instance) : Enumeration (RequiredChoice p) :=
  sigmaEnumeration (finEnumeration p.tables.length) (fun t => (columns p t).product (rows p t))

def requiredInventory (p : Instance) (norm : HiddenTableLayout.Normalized p) :
    Enumeration (Orientation (@CompactEdgeBalance.needed p)) :=
  image (requiredChoices p) (requiredChoice p) (choice_injective p norm) (choice_onto p)

theorem sum_over_list {A : Type} (xs : List A) (weight : A → Nat) :
    ((List.finRange xs.length).map (fun i => weight (xs.get i))).sum=(xs.map weight).sum := by
  have read : List.ofFn xs.get=xs := List.ofFn_getElem
  rw [List.finRange,List.map_ofFn]
  change (List.ofFn (weight ∘ xs.get)).sum=_
  rw [← List.map_ofFn,read]

def needCapacity (p : Instance) : Nat :=
  (p.tables.map (fun t => ((t.scope.map (fun v => (p.domain v).length)).sum)*t.tuples.length)).sum

theorem required_count (p : Instance) (norm : HiddenTableLayout.Normalized p) :
    (requirements p).values.length=needCapacity p := by
  rw [inventory_length (requirements p) (requiredInventory p norm)]
  simp only [requiredInventory,image]
  rw [List.length_map,requiredChoices,sigma_length]
  have column_count (t : Fin p.tables.length) :
      (columns p t).values.length=((p.tables.get t).scope.map (fun v => (p.domain v).length)).sum := by
    change (@sigmaEnumeration (Fin (p.tables.get t).scope.length)
      (fun c => Fin (p.domain ((p.tables.get t).scope.get c)).length)
      (finEnumeration (p.tables.get t).scope.length)
      (fun c => finEnumeration (p.domain ((p.tables.get t).scope.get c)).length)).values.length=_
    rw [sigma_length]
    simp only [finEnumeration,List.length_finRange]
    exact sum_over_list (p.tables.get t).scope (fun v => (p.domain v).length)
  have row_count (t : Fin p.tables.length) :
      (rows p t).values.length=(p.tables.get t).tuples.length := by
    exact List.length_finRange
  simp only [Enumeration.product_length,column_count,row_count,finEnumeration,needCapacity]
  exact sum_over_list p.tables
    (fun t => (t.scope.map (fun v => (p.domain v).length)).sum * t.tuples.length)

theorem allowed_count (p : Instance) (norm : HiddenTableLayout.Normalized p)
    (typed : TableLabels.WellTyped p) :
    (incidences p).values.length=(p.tables.map (fun t => t.scope.length*t.tuples.length)).sum := by
  rw [inventory_length (incidences p) (OrderedIncidenceCounts.hostLinks p norm typed)]
  exact OrderedIncidenceCounts.host_count p norm typed

theorem compact_host_edges (p : Instance) (norm : HiddenTableLayout.Normalized p)
    (typed : TableLabels.WellTyped p) :
    (FiniteGraphCounts.edges (GraphMapBits.compact p).host).length=
      crossCapacity p-(needCapacity p-(p.tables.map (fun t => t.scope.length*t.tuples.length)).sum) := by
  have balance := host_balance p
  rw [ordered_count,required_count p norm,allowed_count p norm typed] at balance
  have subset : (incidences p).values.length ≤ (requirements p).values.length := by
    simp only [incidences,requirements,Enumeration.map,List.length_map,FiniteModels.filterEnumeration_length]
    have unique : ((ordered p).values.filter (linkBit p)).Nodup := (ordered p).nodup.filter _
    exact unique.length_le_of_subset (by
      intro w found
      obtain ⟨member,good⟩ := List.mem_filter.mp found
      exact List.mem_filter.mpr ⟨member,specific p w good⟩)
  rw [required_count p norm,allowed_count p norm typed] at subset
  omega

end NPFormal.CompactEdgeCapacities
