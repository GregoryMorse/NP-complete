import SquareBlock
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SquarePlan
open IntegerSums HardPathCuts SatCutSimple SquareBlock
open HardPathGraph (edgeScore)
open CutPathPlan (Plan keptEdge project)
open WeightedCutExpansion (unweighted count negativeClones negatives soft earlier perm_score)
variable {n : Nat}

def initial (es : List (CutBridge.Edge n)) : Plan n where
  dim := n
  contains := Nat.le_refl _
  edges := es
  maximum := edgeScore es
  extend := id
  projects _ := rfl
  exact w := ⟨Int.le_refl _,by
    have same : project (Nat.le_refl n) w=w := funext fun i => congrArg w (Fin.ext rfl)
    exact ⟨fun _ => same,fun _ => rfl⟩⟩

abbrev Contact (n : Nat) := CutBridge.Edge n × Bool

def value (w : Fin n → Bool) (j : Contact n) : Int := top j.2 (w j.1.first) (w j.1.second)

def build (p : Plan n) : List (Contact n) → Plan n
  | [] => p
  | j::rest => build (put p j.1 j.2) rest

theorem costs (p : Plan n) (js : List (Contact n)) :
    (build p js).dim = p.dim + 3*js.length ∧
    (build p js).edges.length = p.edges.length + 5*js.length := by
  induction js generalizing p with
  | nil => simp [build]
  | cons j rest ih =>
    rw [build,(ih _).2,(ih _).1]
    simp [put,edges]
    omega

theorem maximum (p : Plan n) (js : List (Contact n)) (w : Fin n → Bool) :
    (build p js).maximum w = p.maximum w + total js (value w) := by
  induction js generalizing p with
  | nil => simp [build,total]
  | cons j rest ih =>
    rw [build,ih]
    simp [total,value,put,Int.add_assoc]

theorem block_keys (e : CutBridge.Edge n) (neg : Bool) :
    (keys (edges e neg)).Nodup ∧ ∀ k∈keys (edges e neg), n≤k.2 := by
  have ab := e.ordered
  have fit := e.second.isLt
  cases neg <;> simp [keys,key,edges,spoke,port,prev,List.nodup_cons] <;> omega

theorem build_keys (p : Plan n) (js : List (Contact n)) (old : (keys p.edges).Nodup) :
    (keys (build p js).edges).Nodup := by
  induction js generalizing p with
  | nil => exact old
  | cons j rest ih =>
    rw [build]
    apply ih
    let block := edges (keptEdge p.contains j.1) j.2
    have same : keys (put p j.1 j.2).edges = keys p.edges ++ keys block := by
      unfold put
      simp only [keys,List.map_append]
      rw [← keys,retained_keys]
      rfl
    rw [same,List.nodup_append]
    have h := block_keys (keptEdge p.contains j.1) j.2
    exact ⟨old,h.1,disjoint_ranges p.dim (keys_bound p.edges) h.2⟩

def direct (es : List (SignedCut.Edge n)) : List (CutBridge.Edge n) :=
  (es.filter fun e => decide (0 < e.amount)).map unweighted

def copies (e : SignedCut.Edge n) : Nat := e.amount.natAbs - (if 0 < e.amount then 1 else 0)

def contacts (es : List (SignedCut.Edge n)) : List (Contact n) :=
  es.flatMap fun e => List.replicate (copies e) (unweighted e,decide (e.amount < 0))

def plan (p : SignedCut.Instance) : Plan p.n :=
  build (initial (direct p.edges)) (contacts p.edges)

theorem balance (p : SignedCut.Instance) :
    soft p = (direct p.edges).length + (contacts p.edges).length := by
  unfold soft count
  induction p.edges with
  | nil => rfl
  | cons e es ih =>
    by_cases h : 0 < e.amount <;> simp [direct,contacts,copies,h] at ih ⊢ <;> omega

theorem unit_value (w : Fin n → Bool) (e : SignedCut.Edge n) :
    (if 0 < e.amount then link (w e.first) (w e.second) else 0) +
      (copies e : Int) * value w (unweighted e,decide (e.amount < 0)) =
    SignedCut.edgeValue w e + (negativeClones e : Int) + 4*(copies e : Int) := by
  change _ = e.amount * link (w e.first) (w e.second) + _ + _
  have small : link (w e.first) (w e.second) = 0 ∨ link (w e.first) (w e.second) = 1 := by
    cases w e.first <;> cases w e.second <;> decide
  by_cases neg : e.amount < 0
  · have h : ¬0 < e.amount := by omega
    rcases small with he|he <;>
      simp [value,top,unweighted,negativeClones,neg,h,copies,WeightedCutExpansion.phase_bonus,he] <;> omega
  · rcases small with he|he <;>
      simp [value,top,unweighted,negativeClones,neg,copies,he] <;> split <;> omega

theorem plan_score (p : SignedCut.Instance) (w : Fin p.n → Bool) :
    (plan p).maximum w = SignedCut.score p w + (negatives p : Int) + 4*((contacts p.edges).length : Int) := by
  rw [plan,maximum]
  change edgeScore (direct p.edges) w + _ = _
  unfold SignedCut.score negatives count
  induction p.edges with
  | nil => rfl
  | cons e es ih =>
    have step := unit_value w e
    by_cases h : 0 < e.amount <;>
      simp [h,direct,contacts,edgeScore,total,List.map_append,List.sum_append,List.sum_replicate_int,
        unweighted] at ih step ⊢ <;> omega

def output (p : SignedCut.Instance) : CutBridge.Instance :=
  let q := plan p
  ⟨q.dim,q.edges.mergeSort earlier,p.threshold+(negatives p : Int)+4*((contacts p.edges).length : Int)⟩

theorem score_output (p : SignedCut.Instance)
    (w : Fin (plan p).dim → Bool) :
    CutBridge.score (CutBridge.cutBits (output p) w) =
      edgeScore (plan p).edges w := by
  let es := (plan p).edges.mergeSort earlier
  change total (List.finRange es.length) (fun i => (fun e : CutBridge.Edge (plan p).dim =>
    link (w e.first) (w e.second)) (es.get i))=_
  erw [QuadraticNormalize.total_get es (fun e => link (w e.first) (w e.second))]
  exact perm_score _ _ (List.mergeSort_perm _ _) w

theorem anchor_retained (p : SignedCut.Instance) (nonempty : 0<p.n)
    (w : Fin (plan p).dim → Bool) :
    CutBridge.firstFalse (plan p).dim w ↔
      CutBridge.firstFalse p.n (project (plan p).contains w) := by
  have target : 0<(plan p).dim := Nat.lt_of_lt_of_le nonempty (plan p).contains
  rw [CutBridge.firstFalse,CutBridge.firstFalse,dite_eq_left target,dite_eq_left nonempty]
  rfl

theorem accepted_iff (p : SignedCut.Instance) (nonempty : 0<p.n)
    (saturates : ∀ w,CutBridge.firstFalse p.n w → SignedCut.score p w≤p.threshold)
    (w : Fin (plan p).dim → Bool) :
    let q := plan p
    CutBridge.accepts (output p) w ↔
      SignedCut.accepts p (project q.contains w) ∧ q.extend (project q.contains w)=w := by
  dsimp only
  let q := plan p
  let src := project q.contains w
  have anchor := anchor_retained p nonempty w
  have score := score_output p w
  have optimum := plan_score p src
  have graph := q.exact w
  unfold CutBridge.accepts
  change (CutBridge.firstFalse q.dim w ∧
    p.threshold+(negatives p : Int)+4*((contacts p.edges).length : Int)≤CutBridge.score (CutBridge.cutBits (output p) w)) ↔ _
  rw [anchor,score]
  change (CutBridge.firstFalse p.n src ∧ p.threshold+(negatives p : Int)+4*((contacts p.edges).length : Int)≤edgeScore q.edges w) ↔
    ((CutBridge.firstFalse p.n src ∧ p.threshold≤SignedCut.score p src) ∧ q.extend src=w)
  constructor
  · intro ⟨first,good⟩
    have bound := saturates src first
    have limit := graph.1
    change edgeScore q.edges w≤q.maximum src at limit
    change q.maximum src=SignedCut.score p src+(negatives p : Int)+4*((contacts p.edges).length : Int) at optimum
    refine ⟨⟨first,by omega⟩,graph.2.mp ?_⟩
    change edgeScore q.edges w=q.maximum src
    omega
  · rintro ⟨⟨first,base⟩,same⟩
    have equal := graph.2.mpr same
    change edgeScore q.edges w=q.maximum src at equal
    change q.maximum src=SignedCut.score p src+(negatives p : Int)+4*((contacts p.edges).length : Int) at optimum
    exact ⟨first,by omega⟩

def witnesses (p : SignedCut.Instance) (nonempty : 0<p.n)
    (saturates : ∀ w,CutBridge.firstFalse p.n w → SignedCut.score p w≤p.threshold) :
    WitnessEquiv (Solutions SignedCut.problem p) (Solutions CutBridge.problem (output p)) :=
  let q := plan p
  let iff := accepted_iff p nonempty saturates
  { encode w := by
      let word : Fin p.n → Bool := w.val
      refine ⟨q.extend word,(iff _).mpr ?_⟩
      change SignedCut.accepts p (project q.contains (q.extend word)) ∧
        q.extend (project q.contains (q.extend word))=q.extend word
      rw [q.projects]
      exact ⟨w.property,rfl⟩
    decode w := ⟨project q.contains w.val,((iff _).mp w.property).1⟩
    decode_encode w := Subtype.ext (q.projects w.val)
    encode_decode w := Subtype.ext (((iff _).mp w.property).2) }

theorem simple (p : SignedCut.Instance) (unique : (p.edges.map signedKey).Nodup) :
    (keys (output p).edges).Nodup := by
  have ds : (keys (direct p.edges)).Nodup := by
    rw [direct,keys,List.map_map]
    exact ((List.filter_sublist (p:=fun e : SignedCut.Edge p.n => decide (0 < e.amount))
      (l:=p.edges)).map signedKey).nodup unique
  have h := build_keys (initial (direct p.edges)) (contacts p.edges) ds
  exact ((List.mergeSort_perm (plan p).edges earlier).map key).nodup_iff.mpr h

theorem dimensions (p : SignedCut.Instance) :
    (output p).n = p.n + 3*(contacts p.edges).length ∧
    (output p).edges.length = (direct p.edges).length + 5*(contacts p.edges).length := by
  have h := costs (initial (direct p.edges)) (contacts p.edges)
  exact ⟨h.1,(List.mergeSort_perm (plan p).edges earlier).length_eq.trans h.2⟩

end NPFormal.SquarePlan
