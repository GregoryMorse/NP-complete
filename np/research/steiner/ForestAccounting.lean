import OrderedEdgeConnectivity
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ForestAccounting
open OrderedEdgeConnectivity
open FiniteRegions (card indicator)

structure Partition {n : Nat} (active : Fin n → Bool) (labels : Labels n) : Prop where
  inside : ∀ u,active u=true → active (labels u)=true
  fixed : ∀ u,labels (labels u)=labels u

def representative {n : Nat} (active : Fin n → Bool) (labels : Labels n) (u : Fin n) : Bool :=
  active u && (labels u==u)

def components {n : Nat} (active : Fin n → Bool) (labels : Labels n) : Nat :=
  card (List.finRange n) (representative active labels)

theorem initial_ok {n : Nat} (active : Fin n → Bool) : Partition active (initial n) :=
  ⟨fun _ h => h,fun _ => rfl⟩

theorem connect_ok {n : Nat} (active : Fin n → Bool) (labels : Labels n) (e : Edge n)
    (part : Partition active labels) (finish : active e.2=true) :
    Partition active (connect labels e) := by
  constructor
  · intro u on
    by_cases h : labels u=labels e.1
    · simpa only [connect,ite_eq_left h] using part.inside e.2 finish
    · simpa only [connect,ite_eq_right h] using part.inside u on
  · intro u
    by_cases h : labels u=labels e.1
    · have value : connect labels e u=labels e.2 := ite_eq_left h
      rw [value,connect,part.fixed e.2]
      split <;> rfl
    · have value : connect labels e u=labels u := ite_eq_right h
      rw [value,connect,part.fixed u,ite_eq_right h]

theorem representative_connect {n : Nat} (active : Fin n → Bool) (labels : Labels n) (e : Edge n)
    (part : Partition active labels) (different : labels e.1≠labels e.2) (u : Fin n) :
    representative active (connect labels e) u=
      (representative active labels u && (u != labels e.1)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [representative,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  by_cases key : labels u=labels e.1
  · rw [connect,ite_eq_left key]
    refine ⟨fun h => False.elim (different ?_),fun h => False.elim (h.2 (h.1.2.symm.trans key))⟩
    exact key.symm.trans ((congrArg labels h.2).symm.trans (part.fixed e.2))
  · rw [connect,ite_eq_right key]
    exact ⟨fun h => ⟨h,fun same => key (h.2.trans same)⟩,And.left⟩

theorem remove_one {A : Type} [BEq A] [LawfulBEq A]
    (xs : List A) (unique : xs.Nodup) (p : A → Bool) (u : A) (hit : u∈xs) (live : p u=true) :
    card xs (fun v => p v && v != u)+1=card xs p := by
  induction xs with
  | nil => cases hit
  | cons a rest ih =>
    rcases List.mem_cons.mp hit with rfl | inTail
    · have absent := (List.nodup_cons.mp unique).1
      have same : (rest.filter (fun v => p v && v != u))=rest.filter p := by
        apply List.filter_congr
        intro v mem
        have different : v≠u := fun eq => absent (eq ▸ mem)
        simp [different]
      simp [card,live,same]
    · have different : a≠u := by
        intro eq
        exact (List.nodup_cons.mp unique).1 (eq.symm ▸ inTail)
      have tail := ih (List.nodup_cons.mp unique).2 inTail
      unfold card at tail ⊢
      cases hits : p a <;> simp [hits,different,tail,Nat.add_right_comm]

theorem connect_balance {n : Nat} (active : Fin n → Bool) (labels : Labels n) (e : Edge n)
    (part : Partition active labels) (start : active e.1=true) :
    components active (connect labels e)+indicator (labels e.1 != labels e.2)=components active labels := by
  by_cases same : labels e.1=labels e.2
  · simp [connect_same _ _ same,same,indicator]
  · have h : (labels e.1 != labels e.2)=true := bne_iff_ne.mpr same
    have atRoot : representative active labels (labels e.1)=true := by
      simp [representative,part.inside _ start,part.fixed]
    unfold components
    rw [show representative active (connect labels e) =
      (fun u => representative active labels u && (u != labels e.1)) from
      funext (representative_connect active labels e part same),h]
    exact remove_one _ (List.nodup_finRange _) _ _ (List.mem_finRange _) atRoot

def scan {n : Nat} : List (Edge n) → Labels n → Nat × Labels n
  | [],labels => (0,labels)
  | e::es,labels =>
    let tail := scan es (connect labels e)
    (tail.1+indicator (labels e.1 != labels e.2),tail.2)

theorem scan_labels {n : Nat} (es : List (Edge n)) (labels : Labels n) :
    (scan es labels).2=es.foldl connect labels := by
  induction es generalizing labels with
  | nil => rfl
  | cons e rest ih => exact ih _

theorem scan_balance {n : Nat} (active : Fin n → Bool) (es : List (Edge n)) (labels : Labels n)
    (part : Partition active labels) (ends : ∀ e∈es,active e.1=true ∧ active e.2=true) :
    let done := scan es labels
    Partition active done.2 ∧ components active done.2+done.1=components active labels ∧ done.1≤es.length := by
  induction es generalizing labels with
  | nil => exact ⟨part,rfl,Nat.le_refl _⟩
  | cons e rest ih =>
    have head := ends e (List.mem_cons_self ..)
    have step := connect_balance active labels e part head.1
    have tail := ih (connect labels e) (connect_ok active labels e part head.2)
      (fun f mem => ends f (List.mem_cons_of_mem _ mem))
    have add : indicator (labels e.1 != labels e.2)≤1 := by cases (labels e.1 != labels e.2) <;> decide
    refine ⟨tail.1,?_,?_⟩
    · change components active (scan rest (connect labels e)).2+
        ((scan rest (connect labels e)).1+indicator (labels e.1 != labels e.2))=components active labels
      rw [← Nat.add_assoc,tail.2.1,step]
    · change (scan rest (connect labels e)).1+indicator (labels e.1 != labels e.2)≤rest.length+1
      exact Nat.add_le_add tail.2.2 add

theorem components_initial {n : Nat} (active : Fin n → Bool) :
    components active (initial n)=card (List.finRange n) active := by
  unfold components
  have same : representative active (initial n)=active := by funext u; simp [representative,initial]
  rw [same]

def allJoined {n : Nat} (active : Fin n → Bool) (labels : Labels n) : Prop :=
  ∀ u v,active u=true → active v=true → labels u=labels v

theorem joined_count {n : Nat} (active : Fin n → Bool) (labels : Labels n) (part : Partition active labels) :
    allJoined active labels ↔ components active labels≤1 := by
  have hit (u : Fin n) (seen : active u=true) : representative active labels (labels u)=true := by
    simp [representative,part.inside _ seen,part.fixed]
  constructor
  · intro joined
    by_cases someActive : ∃ v,active v=true
    · obtain ⟨v,seen⟩ := someActive
      have bounded := remove_one (List.finRange n) (List.nodup_finRange n)
        (representative active labels) (labels v) (List.mem_finRange _) (hit v seen)
      have empty : ((List.finRange n).filter (fun u => representative active labels u && u != labels v))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro u _
        cases check : representative active labels u
        · simp [check]
        · obtain ⟨on,root⟩ := Bool.and_eq_true_iff.mp check
          have eq := (beq_iff_eq.mp root).symm.trans (joined u v on seen)
          simp [eq]
      have zero : card (List.finRange n) (fun u => representative active labels u && u != labels v)=0 :=
        congrArg List.length empty
      rw [zero,Nat.zero_add] at bounded
      exact Nat.le_of_eq bounded.symm
    · have empty : ((List.finRange n).filter (representative active labels))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro u _
        cases h : active u
        · simp [representative,h]
        · exact False.elim (someActive ⟨u,h⟩)
      change ((List.finRange n).filter (representative active labels)).length≤1
      rw [empty]
      exact Nat.zero_le _
  · intro few a b start finish
    by_cases different : labels a=labels b
    · exact different
    exfalso
    have remaining : labels b∈(List.finRange n).filter
        (fun u => representative active labels u && u != labels a) :=
      List.mem_filter.mpr ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨hit b finish,bne_iff_ne.mpr (Ne.symm different)⟩⟩
    have positive := List.length_pos_of_mem remaining
    have drop := remove_one (List.finRange n) (List.nodup_finRange n)
      (representative active labels) (labels a) (List.mem_finRange _) (hit a start)
    change 0<card (List.finRange n) (fun u => representative active labels u && u != labels a) at positive
    change card (List.finRange n) (representative active labels)≤1 at few
    omega

theorem joined_exact {n : Nat} (active : Fin n → Bool) (labels : Labels n)
    (part : Partition active labels) (joined : allJoined active labels) :
    components active labels=indicator ((List.finRange n).any active) := by
  have upper := (joined_count active labels part).mp joined
  cases live : (List.finRange n).any active
  · have empty : ((List.finRange n).filter (representative active labels))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro u mem
      have off := List.any_eq_false.mp live u mem
      simp [representative,off]
    exact congrArg List.length empty
  · obtain ⟨u,_,on⟩ := List.any_eq_true.mp live
    have hit : representative active labels (labels u)=true := by
      simp [representative,part.inside _ on,part.fixed]
    have positive := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _,hit⟩)
    change 0<components active labels at positive
    change components active labels=1
    omega

def hasNoClosingEdge {n : Nat} (old : List (Edge n)) : List (Edge n) → Prop
  | [] => True
  | e::es => ¬WalkComponents.Connected (adjacent old) e.1 e.2 ∧ hasNoClosingEdge (old++[e]) es

theorem scan_no_closure {n : Nat} (old es : List (Edge n)) (labels : Labels n)
    (ok : ∀ u v,labels u=labels v ↔ WalkComponents.Connected (adjacent old) u v) :
    (scan es labels).1=es.length ↔ hasNoClosingEdge old es := by
  induction es generalizing old labels with
  | nil => simp [scan,hasNoClosingEdge]
  | cons e rest ih =>
    have tail := ih (old++[e]) (connect labels e) (connect_correct old e labels ok)
    have maxMerges (ls : List (Edge n)) (lsLabels : Labels n) : (scan ls lsLabels).1≤ls.length := by
      induction ls generalizing lsLabels with
      | nil => exact Nat.le_refl _
      | cons f fs next =>
        have add : indicator (lsLabels f.1 != lsLabels f.2)≤1 := by cases (lsLabels f.1 != lsLabels f.2) <;> decide
        exact Nat.add_le_add (next (connect lsLabels f)) add
    change (scan rest (connect labels e)).1+indicator (labels e.1 != labels e.2)=rest.length+1 ↔ _
    rw [hasNoClosingEdge,← ok e.1 e.2,← tail]
    have limit := maxMerges rest (connect labels e)
    by_cases same : labels e.1=labels e.2
    · simp [same,indicator,show (scan rest (connect labels e)).1≠rest.length+1 by omega]
    · have h : (labels e.1 != labels e.2)=true := bne_iff_ne.mpr same
      simp [same,h,indicator]

/-- The native edge scan accepts every merge precisely when a connected
    active subgraph has the edge census of a tree, including the empty tree. -/
theorem tree_census {n : Nat} (active : Fin n → Bool) (es : List (Edge n))
    (ends : ∀ e∈es,active e.1=true ∧ active e.2=true) :
    let connected := ∀ u v,active u=true → active v=true → WalkComponents.Connected (adjacent es) u v
    connected ∧ hasNoClosingEdge [] es ↔
      connected ∧ es.length+indicator ((List.finRange n).any active)=card (List.finRange n) active := by
  let done := scan es (initial n)
  have counted := scan_balance active es (initial n) (initial_ok active) ends
  have independent := scan_no_closure [] es (initial n) (initial_correct n)
  apply and_congr_right
  intro connected
  have joined : allJoined active done.2 := by
    intro u v first second
    change (scan es (initial n)).2 u=(scan es (initial n)).2 v
    rw [scan_labels]
    exact (labels_correct es u v).mpr (connected u v first second)
  have reps := joined_exact active done.2 counted.1 joined
  have balance := counted.2.1
  rw [components_initial] at balance
  change components active done.2+done.1=card (List.finRange n) active at balance
  rw [reps] at balance
  rw [← independent]
  change done.1=es.length ↔ _
  omega

end NPFormal.ForestAccounting
