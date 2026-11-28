import DeletionPorts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionAsymmetricPorts
open TightCoverBudget
open DeletionFan (Fan edge edge_member missedEdges)
open DeletionPorts (Direction origin destination directions direction_member covered_direction)

/-- The raw recognizer counts paths in each direction independently.
    A direction may have a direct arc, private length-two paths, or both. -/
structure Layout {n : Nat} (p : Fan n) where
  direct : Direction p → Bool
  detours : Direction p → Nat

def width {n : Nat} {p : Fan n} (l : Layout p) (d : Direction p) : Nat :=
  (l.direct d).toNat+l.detours d

def costs {n : Nat} {p : Fan n} (l : Layout p) : Fan n :=
  {p with width := fun i => min (width l (i,false)) (width l (i,true))}

abbrev Path {n : Nat} {p : Fan n} (l : Layout p) := Σ d : Direction p, Fin (l.detours d)

inductive Vertex {n : Nat} {p : Fan n} (l : Layout p) where
  | entry (v : Fin n)
  | exit (v : Fin n)
  | detour (d : Path l)
  deriving DecidableEq

inductive Arc {n : Nat} {p : Fan n} (l : Layout p) where
  | internal (v : Fin n)
  | direct (d : Direction p) (existsArc : l.direct d=true)
  | first (d : Path l)
  | last (d : Path l)
  deriving DecidableEq

def start {n : Nat} {p : Fan n} {l : Layout p} : Arc l → Vertex l
  | .internal v => .entry v
  | .direct d _ => .exit (origin p d)
  | .first d => .exit (origin p d.1)
  | .last d => .detour d

def finish {n : Nat} {p : Fan n} {l : Layout p} : Arc l → Vertex l
  | .internal v => .exit v
  | .direct d _ => .entry (destination p d)
  | .first d => .detour d
  | .last d => .entry (destination p d.1)

inductive Walk {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool) : Vertex l → Vertex l → Prop where
  | step (a : Arc l) (kept : w a=false) : Walk l w (start a) (finish a)
  | append {a b c : Vertex l} : Walk l w a b → Walk l w b c → Walk l w a c

def DAG {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool) : Prop := ∀ v,¬Walk l w v v

def core {n : Nat} {p : Fan n} {l : Layout p} (w : Arc l → Bool) (v : Fin n) : Bool := w (.internal v)

def height {n : Nat} {p : Fan n} {l : Layout p} (w : Arc l → Bool) : Vertex l → Nat
  | .entry v => if core w v then 5 else 2
  | .exit v => if core w v then 0 else 3
  | .detour d => if core w (origin p d.1) then 1 else 4

theorem meets_direction {n : Nat} {p : Fan n} (w : Fin n → Bool) (cover : covers p.edges w)
    (d : Direction p) : (w (origin p d) || w (destination p d))=true := by
  obtain ⟨i,side⟩ := d
  cases side <;> simpa [origin,destination,Bool.or_comm] using cover (edge p i) (edge_member p i)

theorem increasing {n : Nat} {p : Fan n} {l : Layout p} (w : Arc l → Bool)
    (cover : covers p.edges (core w)) (a : Arc l) (kept : w a=false) : height w (start a)<height w (finish a) := by
  cases a with
  | internal v => simp [start,finish,height,core,kept]
  | direct d hd =>
    have touches := meets_direction (core w) cover d
    cases h : core w (origin p d) <;> cases t : core w (destination p d) <;>
      simp [start,finish,height,h,t] at touches ⊢
  | first d =>
    cases h : core w (origin p d.1) <;> simp [start,finish,height,h]
  | last d =>
    have touches := meets_direction (core w) cover d.1
    cases h : core w (origin p d.1) <;> cases t : core w (destination p d.1) <;>
      simp [start,finish,height,h,t] at touches ⊢

theorem cover_acyclic {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool)
    (cover : covers p.edges (core w)) : DAG l w := by
  have ordered {a b : Vertex l} (walk : Walk l w a b) : height w a<height w b := by
    induction walk with
    | step arc kept => exact increasing w cover arc kept
    | append _ _ h t => exact Nat.lt_trans h t
  exact fun v cycle => Nat.lt_irrefl (height w v) (ordered cycle)

def hasDirect {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool) (d : Direction p) : Bool :=
  if h : l.direct d=true then !(w (.direct d h)) else false

def survives {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool) (d : Direction p) : Bool :=
  hasDirect l w d || (List.finRange (l.detours d)).any (fun j => !(w (.first ⟨d,j⟩)) && !(w (.last ⟨d,j⟩)))

theorem surviving_walk {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool) (d : Direction p)
    (valid : survives l w d=true) : Walk l w (.exit (origin p d)) (.entry (destination p d)) := by
  rcases Bool.or_eq_true_iff.mp valid with direct | detour
  · by_cases h : l.direct d=true
    · exact Walk.step (.direct d h) (by simpa [hasDirect,h] using direct)
    · simp [hasDirect,h] at direct
  · obtain ⟨j,_,stays⟩ := List.any_eq_true.mp detour
    have openPath : w (.first ⟨d,j⟩)=false ∧ w (.last ⟨d,j⟩)=false := by simpa using stays
    exact Walk.append (Walk.step (.first ⟨d,j⟩) openPath.1) (Walk.step (.last ⟨d,j⟩) openPath.2)

def blockedSide {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool) (i : Fin p.edges.length) : Direction p :=
  (i,survives l w (i,false))

theorem blocked {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool) (i : Fin p.edges.length)
    (ok : DAG l w) (left : core w (edge p i).1=false) (right : core w (edge p i).2=false) :
    survives l w (blockedSide l w i)=false := by
  cases go : survives l w (i,false)
  · simp [blockedSide,go]
  · cases back : survives l w (i,true)
    · simp [blockedSide,go,back]
    · have a := Walk.step (l:=l) (w:=w) (.internal (edge p i).1) left
      have b := Walk.step (l:=l) (w:=w) (.internal (edge p i).2) right
      have cycle := Walk.append a (Walk.append (surviving_walk l w (i,false) go)
        (Walk.append b (surviving_walk l w (i,true) back)))
      exact (ok _ cycle).elim

def directArcs {n : Nat} {p : Fan n} (l : Layout p) (d : Direction p) : List (Arc l) :=
  if h : l.direct d=true then [.direct d h] else []

def pathArcs {n : Nat} {p : Fan n} (l : Layout p) (d : Direction p) : List (Arc l) :=
  (List.finRange (l.detours d)).flatMap (fun j => [.first ⟨d,j⟩,.last ⟨d,j⟩])

def auxArcs {n : Nat} {p : Fan n} (l : Layout p) : List (Arc l) :=
  (directions p).flatMap (fun d => directArcs l d ++ pathArcs l d)

def deletedAux {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool) : List (Arc l) :=
  (auxArcs l).filter w

def deletedPathSlot {n : Nat} {p : Fan n} {l : Layout p} (w : Arc l → Bool) (d : Path l) : Arc l :=
  if w (.first d) then .first d else .last d

def payments {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool) (d : Direction p) : List (Arc l) :=
  directArcs l d ++ (List.finRange (l.detours d)).map (fun j => deletedPathSlot w ⟨d,j⟩)

theorem payment_width {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool) (d : Direction p) :
    (payments l w d).length=width l d := by
  cases front : l.direct d <;> simp [payments,width,directArcs,front,Nat.add_comm]

theorem payment_selected {n : Nat} {p : Fan n} {l : Layout p} (w : Arc l → Bool) (d : Direction p)
    (closed : survives l w d=false) (a : Arc l) (member : a∈payments l w d) : a∈deletedAux l w := by
  apply List.mem_filter.mpr
  have closedParts := Bool.or_eq_false_iff.mp closed
  rcases List.mem_append.mp member with direct | detour
  · have arcPresent : l.direct d=true := by
      apply Decidable.byContradiction
      intro neq
      simp [directArcs,neq] at direct
    have eq : a=.direct d arcPresent := by simpa [directArcs,arcPresent] using direct
    exact ⟨List.mem_flatMap.mpr ⟨d,direction_member p d,List.mem_append.mpr (Or.inl direct)⟩,
      eq.symm ▸ (by simpa [hasDirect,arcPresent] using closedParts.1)⟩
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp detour
    have hit : w (.first ⟨d,j⟩)=true ∨ w (.last ⟨d,j⟩)=true := by
      have none := List.any_eq_false.mp closedParts.2 j (List.mem_finRange j)
      cases a : w (.first ⟨d,j⟩) <;> cases b : w (.last ⟨d,j⟩) <;> simp [a,b] at none ⊢
    have inPath : deletedPathSlot w ⟨d,j⟩∈pathArcs l d := by
      apply List.mem_flatMap.mpr
      exact ⟨j,List.mem_finRange _,by cases v : w (.first ⟨d,j⟩) <;> simp [deletedPathSlot,v]⟩
    refine ⟨List.mem_flatMap.mpr ⟨d,direction_member p d,List.mem_append.mpr (Or.inr inPath)⟩,?_⟩
    cases first : w (.first ⟨d,j⟩) <;> simp [deletedPathSlot,first] at hit ⊢
    exact hit

def arcDirection {n : Nat} {p : Fan n} {l : Layout p} : Arc l → Option (Direction p)
  | .internal _ => none
  | .direct d _ => some d
  | .first d | .last d => some d.1

def pathIndex {n : Nat} {p : Fan n} {l : Layout p} : Arc l → Option Nat
  | .first d | .last d => some d.2.val
  | _ => none

theorem payment_direction {n : Nat} {p : Fan n} {l : Layout p} (w : Arc l → Bool) (d : Direction p)
    (a : Arc l) (member : a∈payments l w d) : arcDirection a=some d := by
  rcases List.mem_append.mp member with front | rest
  · by_cases h : l.direct d=true
    · have eq : a=.direct d h := by simpa [directArcs,h] using front
      exact eq.symm ▸ rfl
    · simp [directArcs,h] at front
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp rest
    cases kept : w (.first ⟨d,j⟩) <;> simp [deletedPathSlot,kept,arcDirection]

theorem payment_nodup {n : Nat} {p : Fan n} {l : Layout p} (w : Arc l → Bool) (d : Direction p) :
    (payments l w d).Nodup := by
  have tag (j : Fin (l.detours d)) : pathIndex (deletedPathSlot w ⟨d,j⟩)=some j.val := by
    cases h : w (.first ⟨d,j⟩) <;> simp [deletedPathSlot,h,pathIndex]
  have detours : ((List.finRange (l.detours d)).map (fun j => deletedPathSlot w ⟨d,j⟩)).Nodup :=
    (List.nodup_finRange _).map _ (fun a b ne eq => ne (Fin.ext (by
      have equal := congrArg pathIndex eq
      rw [tag,tag] at equal
      exact Option.some.inj equal)))
  by_cases h : l.direct d=true
  · unfold payments
    rw [directArcs,dite_eq_left h]
    change (Arc.direct d h:: _).Nodup
    refine List.nodup_cons.mpr ⟨?_,detours⟩
    intro present
    obtain ⟨j,_,same⟩ := List.mem_map.mp present
    have equal := congrArg pathIndex same
    rw [tag] at equal
    contradiction
  · simpa [payments,directArcs,h] using detours

theorem distinct_payments {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool)
    (ids : List (Fin p.edges.length)) (unique : ids.Nodup) :
    (ids.flatMap (fun i => payments l w (blockedSide l w i))).Nodup := by
  induction ids with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨new,clean⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨payment_nodup w _,ih clean,?_⟩
    intro a first b later equal
    obtain ⟨j,jMem,has⟩ := List.mem_flatMap.mp later
    have f := payment_direction w _ a first
    have s := payment_direction w _ b has
    rw [equal,s] at f
    have id : j=i := congrArg Prod.fst (Option.some.inj f)
    exact new (id ▸ jMem)

theorem weighted_charges {n : Nat} {p : Fan n} (l : Layout p) (w : Arc l → Bool) (ok : DAG l w) :
    ((missedEdges (costs l) (core w)).map (costs l).width).sum≤(deletedAux l w).length := by
  let missing := missedEdges p (core w)
  let paid := fun i => payments l w (blockedSide l w i)
  have disjoint : ((missing.map paid).flatten).Nodup := by
    rw [← List.flatMap_def]
    exact distinct_payments l w missing ((List.nodup_finRange _).filter _)
  have deleted : ∀ group∈missing.map paid,∀ a∈group,a∈deletedAux l w := by
    intro group member a selected
    obtain ⟨i,uncovered,rfl⟩ := List.mem_map.mp member
    have none := (List.mem_filter.mp uncovered).2
    have left : core w (edge p i).1=false := by cases h : core w (edge p i).1 <;> simp [h] at none ⊢
    have right : core w (edge p i).2=false := by cases h : core w (edge p i).2 <;> simp [h] at none ⊢
    exact payment_selected w _ (blocked l w i ok left right) a selected
  have lower (i : Fin p.edges.length) : (costs l).width i≤(paid i).length := by
    rw [payment_width]
    change min (width l (i,false)) (width l (i,true))≤width l (i,survives l w (i,false))
    cases h : survives l w (i,false)
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_right _ _
  have summed (ids : List (Fin p.edges.length)) :
      (ids.map (costs l).width).sum≤((ids.map paid).map List.length).sum := by
    induction ids with
    | nil => exact Nat.le_refl 0
    | cons i tail ih => exact Nat.add_le_add (lower i) ih
  exact Nat.le_trans (summed missing) (private_charge_sum _ _ disjoint deleted)

end NPFormal.DeletionAsymmetricPorts
