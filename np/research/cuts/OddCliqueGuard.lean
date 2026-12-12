import CutBridge
import OddCliqueGap
import FlagMargin
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.OddCliqueGuard
open CutBridge

def pairs (p : Instance) : List (Fin p.n × Fin p.n) :=
  p.edges.map (fun e => (e.first,e.second))

def active (p : Instance) : List (Fin p.n) :=
  (List.finRange p.n).filter (fun v => (pairs p).any (fun e => e.1 == v || e.2 == v))

def order (p : Instance) : Nat := (active p).length
def half (p : Instance) : Nat := order p / 2
def largest (p : Instance) : Nat := half p * (half p+1)

/-- This check uses exactly the vertex-set cardinality, edge cardinality
    and signed threshold checked by the Python guard. The distinctness
    of edges is supplied by the common normalized input convention. -/
def guard (p : Instance) : Bool :=
  decide (3≤order p ∧ order p % 2=1 ∧ p.edges.length=order p*(order p-1)/2 ∧
    p.threshold=(largest p : Int)-1)

theorem guard_iff (p : Instance) : guard p=true ↔
    3≤order p ∧ order p % 2=1 ∧ p.edges.length=order p*(order p-1)/2 ∧
      p.threshold=(largest p : Int)-1 := by simp [guard]

private theorem endpoints (p : Instance) {e : Fin p.n × Fin p.n} (mem : e∈pairs p) :
    e.1∈active p ∧ e.2∈active p := by
  have hit {v : Fin p.n} (endpoint : e.1=v ∨ e.2=v) : v∈active p :=
    List.mem_filter.mpr ⟨List.mem_finRange v,List.any_eq_true.mpr ⟨e,mem,by simpa using endpoint⟩⟩
  exact ⟨hit (.inl rfl),hit (.inr rfl)⟩

private theorem forward_lt (p : Instance) {e : Fin p.n × Fin p.n} (mem : e∈pairs p) :
    e.1.val<e.2.val := by
  obtain ⟨edge,_,rfl⟩ := List.mem_map.mp mem
  exact edge.ordered

private def box {A : Type} (xs ys : List A) : List (A × A) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

private theorem mem_box {A : Type} {xs ys : List A} {e : A × A} :
    e∈box xs ys ↔ e.1∈xs ∧ e.2∈ys := by
  rcases e with ⟨x,y⟩
  simp [box]

private theorem box_nodup {A : Type} {xs ys : List A} (ux : xs.Nodup) (uy : ys.Nodup) :
    (box xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact uy.map (fun y => (x,y)) (fun _ _ ne eq => ne (congrArg Prod.snd eq))
  · apply ux.imp
    intro x y ne a ma b mb eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ma
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mb
    exact ne (congrArg Prod.fst eq)

private theorem box_length {A : Type} (xs ys : List A) : (box xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [box]
  | cons x rest ih =>
    change (ys.map (fun y => (x,y)) ++ box rest ys).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

private def squareTape (p : Instance) : List (Fin p.n × Fin p.n) :=
  pairs p ++ (pairs p).map Prod.swap ++ (active p).map (fun v => (v,v))

private theorem square_nodup (p : Instance) (unique : (pairs p).Nodup) :
    (squareTape p).Nodup := by
  have activeUnique := (List.nodup_finRange p.n).filter
    (fun v => (pairs p).any (fun e => e.1 == v || e.2 == v))
  change (active p).Nodup at activeUnique
  have rev_lt {e : Fin p.n × Fin p.n} (mem : e∈(pairs p).map Prod.swap) : e.2.val<e.1.val := by
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
    exact forward_lt p ma
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨unique,unique.map Prod.swap (fun _ _ ne eq => ne (Prod.swap_inj.mp eq)),?_⟩,
    activeUnique.map _ (fun _ _ ne eq => ne (congrArg Prod.fst eq)),?_⟩
  · intro a ma b mb eq
    subst b
    have left := forward_lt p ma
    have right := rev_lt mb
    omega
  · intro a ma b mb eq
    subst a
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mb
    rcases List.mem_append.mp ma with f|r
    · exact Nat.lt_irrefl _ (forward_lt p f)
    · exact Nat.lt_irrefl _ (rev_lt r)

private theorem tape_subset (p : Instance) : squareTape p ⊆ box (active p) (active p) := by
  intro e mem
  apply mem_box.mpr
  rcases List.mem_append.mp mem with left|diag
  · rcases List.mem_append.mp left with original|reverse
    · exact endpoints p original
    · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp reverse
      exact (endpoints p ma).symm
  · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp diag
    exact ⟨mv,mv⟩

theorem order_odd (p : Instance) (h : guard p=true) : order p=2*half p+1 := by
  have eq := Nat.mod_add_div (order p) 2
  rw [(guard_iff p).mp h |>.2.1] at eq
  unfold half
  omega

private theorem tape_length (p : Instance) (h : guard p=true) :
    (squareTape p).length = (box (active p) (active p)).length := by
  have odd := order_odd p h
  have edgeEq := ((guard_iff p).mp h).2.2.1
  have prod : order p*(order p-1)=2*(order p*half p) := calc
    _ = order p*(2*half p) := by rw [show order p-1=2*half p by omega]
    _ = _ := by ac_rfl
  have elen : p.edges.length=order p*half p := by rw [prod] at edgeEq; omega
  have complete : order p*order p = 2*(order p*half p)+order p := by
    calc
      _ = order p*(2*half p+1) := congrArg (fun x => order p*x) odd
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]; congr 1; ac_rfl
  rw [box_length]
  change (squareTape p).length=order p*order p
  simp only [squareTape,pairs,List.length_append,List.length_map]
  change p.edges.length+p.edges.length+order p=order p*order p
  rw [elen,complete]
  omega

private theorem complete_tape (p : Instance) (unique : (pairs p).Nodup) (h : guard p=true) :
    (squareTape p).Perm (box (active p) (active p)) := by
  have activeUnique : (active p).Nodup := (List.nodup_finRange _).filter _
  apply (List.perm_ext_iff_of_nodup (square_nodup p unique) (box_nodup activeUnique activeUnique)).mpr
  intro v
  refine ⟨fun m => tape_subset p m,?_⟩
  intro m
  apply Classical.byContradiction
  intro absent
  have extra : (v::squareTape p).Nodup := List.nodup_cons.mpr ⟨absent,square_nodup p unique⟩
  have le := extra.length_le_of_subset (fun x hx =>
    (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ m) (fun seen => tape_subset p seen))
  simp [tape_length p h] at le
  omega

private def mixed {A : Type} (w : A → Bool) (e : A × A) : Bool := !w e.1 && w e.2
private def different {A : Type} (w : A → Bool) (e : A × A) : Bool := CutRows.cut (w e.1) (w e.2)

private theorem mixed_box {A : Type} (w : A → Bool) (xs ys : List A) :
    ((box xs ys).filter (mixed w)).length = (xs.filter (fun v => !w v)).length*(ys.filter w).length := by
  induction xs with
  | nil => simp [box]
  | cons x rest ih =>
    change ((ys.map (fun y => (x,y)) ++ box rest ys).filter (mixed w)).length = _
    rw [List.filter_append,List.length_append,ih,List.filter_map,List.length_map]
    cases h : w x <;> simp [mixed,Function.comp_def,h,Nat.add_mul,Nat.add_comm]

private theorem mixed_pairs {A : Type} (w : A → Bool) (es : List (A × A)) :
    (es.filter (mixed w)).length + ((es.map Prod.swap).filter (mixed w)).length =
      (es.filter (different w)).length := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases h₁ : w e.1 <;> cases h₂ : w e.2 <;>
      simp [mixed,different,CutRows.cut,h₁,h₂] <;> omega

private theorem mixed_diagonal {A : Type} (w : A → Bool) (xs : List A) :
    ((xs.map (fun v => (v,v))).filter (mixed w)).length=0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases h : w x <;> simp [mixed,h,ih]

private theorem score_pairs (p : Instance) (w : Fin p.n → Bool) :
    score (cutBits p w) = ((pairs p).filter (different w)).length := by
  have inv : ((List.finRange p.edges.length).map p.edges.get)=p.edges := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  have mapped := congrArg (List.map (fun e : Edge p.n => (e.first,e.second))) inv
  simp only [List.map_map,Function.comp_def] at mapped
  have same := congrArg (fun es => (es.filter (different w)).length) mapped
  rw [List.filter_map,List.length_map] at same
  exact (FlagMargin.score_eq (cutBits p w)).trans (congrArg Int.ofNat same)

theorem cut_score (p : Instance) (unique : (pairs p).Nodup) (h : guard p=true) (w : Fin p.n → Bool) :
    let t := ((active p).filter w).length
    score (cutBits p w)=(t : Int)*(2*(half p : Int)+1-t) := by
  dsimp only
  let t := ((active p).filter w).length
  let other := ((active p).filter (fun v => !w v)).length
  have coverage : order p = t+other := by
    simpa [order,t,other,List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP w (l:=active p))
  have counts := ((complete_tape p unique h).filter (mixed w)).length_eq
  rw [mixed_box] at counts
  change ((squareTape p).filter (mixed w)).length = other*t at counts
  simp only [squareTape,List.filter_append,List.length_append,mixed_pairs,mixed_diagonal,Nat.add_zero] at counts
  have odd := order_odd p h
  have otherEq : (other : Int)=2*(half p : Int)+1-(t : Int) := by omega
  rw [score_pairs,counts,Int.natCast_mul,otherEq,Int.mul_comm]

theorem qualifying_score (p : Instance) (unique : (pairs p).Nodup) (guarded : guard p=true)
    (w : Fin p.n → Bool) (sat : accepts p w) : score (cutBits p w) = (largest p : Int) := by
  have counts := cut_score p unique guarded w
  have above := sat.2
  rw [((guard_iff p).mp guarded).2.2.2,counts] at above
  rw [counts]
  apply OddCliqueGap.accepted_score
  simpa [largest,Int.natCast_mul,Int.natCast_add] using above

end NPFormal.OddCliqueGuard
