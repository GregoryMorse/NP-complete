import LayerSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace Layered
open NPFormal FiniteDomainTables TableIncidence

open OrderedGraphSizes (emitted patternIncidences hostIncidences)
open FiniteGraphCounts (arcEnumeration arcEnumeration_length)
open OrderedIncidenceCounts

variable (p : Instance) (extra : Fin (order p) → Nat)
variable (norm : HiddenTableLayout.Normalized p) (typed : TableLabels.WellTyped p)

def incidenceCost :=
  ((hostLinks p norm typed).values.map (fun e => (extra e.val.1.1 + 1)*(extra e.val.2.1 + 1))).sum

def gapCost :=
  ((arcEnumeration (gap p)).values.map (fun e =>
    width p (base p extra) e.val.1 * width p (base p extra) e.val.2)).sum

def picks (i : Fin (order p)) : Enumeration (Pick p (base p extra) i) :=
  ((finEnumeration (GraphVertexCodec.capacities p i)).map
    (GraphVertexCodec.castTypes (GraphVertexCodec.capacities_type p i)).symm).product
      (finEnumeration (extra i + 1))

theorem picks_length (i) : (picks p extra i).values.length=width p (base p extra) i := by
  simp [picks,Enumeration.product_length,Enumeration.map,finEnumeration,width,base]

theorem hostSize :
    (HamiltonianBounds.arcs (graph p (base p extra)).host).length =
      incidenceCost p extra norm typed + gapCost p extra := by
  let inc : Enumeration (Inc p extra) :=
    sigmaEnumeration (hostLinks p norm typed) (fun e =>
      (finEnumeration (extra e.val.1.1+1)).product (finEnumeration (extra e.val.2.1+1)))
  let fill : Enumeration (Fill p extra) := sigmaEnumeration (arcEnumeration (gap p))
    (fun e => (picks p extra e.val.1).product (picks p extra e.val.2))
  have eq := length ((asRaw _ _).trans (hostCode p extra)) (arcEnumeration _) (inc.sum fill)
  simpa only [arcEnumeration_length,Enumeration.sum_length,inc,fill,sigma_length,
    Enumeration.product_length,picks_length,finEnumeration,List.length_finRange,
    incidenceCost,gapCost] using eq

theorem sizes :
    emitted (graph p (base p extra)) =
    (order p,patternIncidences p + (arcEnumeration (gap p)).values.length,
      ((List.finRange (order p)).map (width p (base p extra))).sum,
      incidenceCost p extra norm typed + gapCost p extra) := by
  change (order p,(HamiltonianBounds.arcs (mandatory p)).length,
    SequentialSlots.size (order p) (width p (base p extra)),
    (HamiltonianBounds.arcs (graph p (base p extra)).host).length)=_
  rw [patternSize p norm,SequentialSlots.size_eq_sum,hostSize p extra norm typed]

theorem ones {A : Type} (xs : List A) : (xs.map (fun _ => 1 : A → Nat)).sum=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih,Nat.add_comm]

theorem closed (mode : GraphMapRelations.Mode) (x : Input) (live : CSPCNF.bad x.val.val=false) :
    let q := core x
    let d := ((List.finRange q.n).map (fun i => (q.domain i).length)).sum +
      (q.tables.map (fun t => t.tuples.length)).sum
    emitted ((finite mode).map x)=(order q,patternIncidences q + (arcEnumeration (gap q)).values.length,
      d,hostIncidences q + gapCost q (fun _ => 0)) := by
  let q := core x
  have n := ActiveTables.normal x.val.val x.val.property
  have t := ActiveTables.typed x.val.val x.property
  have inc : incidenceCost q (fun _ => 0) n t=hostIncidences q := by
    simp only [incidenceCost,Nat.zero_add,Nat.mul_one,ones,host_count,hostIncidences]
  have vertices : size q (single q)=OrderedGraphMap.hostCount q := by
    have eq : width q (single q)=GraphVertexCodec.capacities q := by
      funext i
      simp [single,width,base]
    exact congrArg (SequentialSlots.size (order q)) eq
  simp only [finite,emit,live,Bool.false_eq_true,not_false_eq_true,dite_eq_right]
  change (order q,(HamiltonianBounds.arcs (mandatory q)).length,size q (single q),
    (HamiltonianBounds.arcs (graph q (base q (fun _ => 0))).host).length)=_
  rw [vertices,OrderedGraphSizes.host_candidates,patternSize q n,hostSize q _ n t,inc]

theorem isolatedVector (n : Nat) : emitted (isolated n)=(1,0,n,0) := by
  unfold OrderedGraphSizes.emitted
  rw [OrderedGraphSizes.empty_arcs (isolated n).pattern (fun _ _ => rfl),
    OrderedGraphSizes.empty_arcs (isolated n).host (fun _ _ => rfl)]
  rfl

theorem badVector (mode : GraphMapRelations.Mode) (x : Input) (k : Nat)
    (bad : CSPCNF.bad x.val.val=true) :
    emitted ((finite mode).map x)=(1,0,0,0) ∧ emitted ((twice mode k).map x)=(1,0,0,0) := by
  simp [finite,twice,emit,emitTwice,bad,isolatedVector]

theorem nullVector (mode : GraphMapRelations.Mode) (x : Input) (k : Nat)
    (live : CSPCNF.bad x.val.val=false) (vacant : order (core x)=0) :
    emitted ((twice mode k).map x)=(1,0,2,0) := by
  simp only [twice,emitTwice,live,Bool.false_eq_true,not_false_eq_true,dite_eq_right,
    vacant,dite_eq_left,isolatedVector]

theorem needsCopy (l : Layout p) (a b : Tags p l) (ne : a≠b) :
    ∃ k, 0<l.extra k := by
  by_cases yes : ∃ k, 0<l.extra k
  · exact yes
  apply False.elim
  apply ne
  funext k
  have zero : ¬0<l.extra k := fun h => yes ⟨k,h⟩
  have ha := Nat.le_of_lt_succ (a k).isLt
  have hb := Nat.le_of_lt_succ (b k).isLt
  apply Fin.ext
  omega

theorem floorFalse (mode : GraphMapRelations.Mode) (q : GraphMapData.Instance)
    (none : Solutions (GraphMapData.problem mode) q → False) :
    OrderedGraphSizes.NoLarger (emitted (isolated 0)) (emitted q) := by
  rw [isolatedVector]
  refine ⟨?_,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  change 1≤q.sources
  by_cases h : q.sources=0
  · let absurdIndex : Fin q.sources → False := fun i =>
      Nat.not_lt_zero i.val (h ▸ i.isLt)
    exact False.elim (none ⟨fun i => (absurdIndex i).elim,
      fun i => (absurdIndex i).elim,fun _ i => (absurdIndex i).elim,
      fun _ i => (absurdIndex i).elim⟩)
  · omega

theorem floorTwo (mode : GraphMapRelations.Mode) (q : GraphMapData.Instance)
    (a b : Solutions (GraphMapData.problem mode) q) (ne : a≠b) :
    OrderedGraphSizes.NoLarger (emitted (isolated 2)) (emitted q) := by
  rw [isolatedVector]
  have diff : ∃ i : Fin q.sources, a.val i ≠ b.val i := by
    by_cases h : ∃ i : Fin q.sources, a.val i ≠ b.val i
    · exact h
    · exact False.elim (ne (Subtype.ext (funext fun i =>
        Classical.byContradiction fun neq => h ⟨i,neq⟩)))
  obtain ⟨i,neq⟩ := diff
  have pos := i.isLt
  have pair : ∀ u v : Fin q.targets, u≠v → 2≤q.targets := by intro u v d; omega
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) pos,Nat.zero_le _,pair _ _ neq,Nat.zero_le _⟩

end Layered
