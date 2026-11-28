import DeletionForestMerge
import DeletionCliqueBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionForestValidity
open TightCoverBudget DeletionForestMerge
open DeletionBidirectedView (Walk)

def Endpoints {V : Type} (u v a b : V) : Prop := (a=u ∧ b=v) ∨ (a=v ∧ b=u)

def eraseEdge {V : Type} (edge : V → V → Prop) (u v a b : V) : Prop :=
  edge a b ∧ ¬Endpoints u v a b

theorem flip {V : Type} (u v a b : V) : Endpoints u v a b ↔ Endpoints u v b a :=
  ⟨fun h => h.elim (fun p => Or.inr ⟨p.2,p.1⟩) (fun p => Or.inl ⟨p.2,p.1⟩),
    fun h => h.elim (fun p => Or.inr ⟨p.2,p.1⟩) (fun p => Or.inl ⟨p.2,p.1⟩)⟩

theorem erase_flip {V : Type} (edge : V → V → Prop) (u v : V) :
    eraseEdge edge u v=eraseEdge edge v u := by
  funext a b
  exact propext (by simp [eraseEdge,Endpoints,or_comm])

theorem erase_symm {V : Type} {edge : V → V → Prop}
    (undirected : ∀ a b,edge a b → edge b a) (u v a b : V) :
    eraseEdge edge u v a b → eraseEdge edge u v b a :=
  fun h => ⟨undirected _ _ h.1,fun rev => h.2 ((flip u v a b).mpr rev)⟩

def Forest {V : Type} (edge : V → V → Prop) : Prop :=
  ∀ a b,edge a b → ¬Connected (eraseEdge edge a b) a b

theorem connected_mono {V : Type} {e f : V → V → Prop} (incl : ∀ a b,e a b → f a b)
    {i j : V} (h : Connected e i j) : Connected f i j := by
  rcases h with same | path
  · exact Or.inl same
  · exact Or.inr (DeletionDirectedInit.walk_map (fun a b step _ _ => ⟨incl a b step,rfl,rfl⟩) path)

theorem erase_new {V : Type} {edge : V → V → Prop}
    (undirected : ∀ a b,edge a b → edge b a) {u v : V} (fresh : ¬edge u v) :
    eraseEdge (Insert edge u v) u v=edge := by
  funext a b
  apply propext
  constructor
  · rintro ⟨(old | direct | back),allowed⟩
    · exact old
    · exact (allowed (Or.inl direct)).elim
    · exact (allowed (Or.inr back)).elim
  · intro old
    refine ⟨Or.inl old,?_⟩
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact fresh old
    · exact fresh (undirected _ _ old)

theorem endpoints_separate {V : Type} {u v a b i j : V}
    (distinct : ¬Endpoints u v a b) (hit : Endpoints u v i j) : ¬Endpoints a b i j := by
  intro bad
  apply distinct
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases bad with ⟨h,k⟩ | ⟨h,k⟩ <;>
    first | exact Or.inl ⟨h.symm,k.symm⟩ | exact Or.inl ⟨k.symm,h.symm⟩ |
      exact Or.inr ⟨h.symm,k.symm⟩ | exact Or.inr ⟨k.symm,h.symm⟩

theorem commute_erase {V : Type} (edge : V → V → Prop) {u v a b : V}
    (distinct : ¬Endpoints u v a b) :
    eraseEdge (Insert edge u v) a b=Insert (eraseEdge edge a b) u v := by
  funext i j
  apply propext
  constructor
  · rintro ⟨(old | direct | back),valid⟩
    · exact Or.inl ⟨old,valid⟩
    · exact Or.inr (Or.inl direct)
    · exact Or.inr (Or.inr back)
  · rintro (⟨old,valid⟩ | direct | back)
    · exact ⟨Or.inl old,valid⟩
    · exact ⟨Or.inr (Or.inl direct),endpoints_separate distinct (Or.inl direct)⟩
    · exact ⟨Or.inr (Or.inr back),endpoints_separate distinct (Or.inr back)⟩

theorem insert_forest {V : Type} {edge : V → V → Prop}
    (undirected : ∀ a b,edge a b → edge b a) {u v : V} (fresh : ¬edge u v) :
    Forest (Insert edge u v) ↔ Forest edge ∧ ¬Connected edge u v := by
  have erased := erase_new undirected fresh
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro a b before bypass
      exact h a b (Or.inl before) (connected_mono (fun _ _ p => ⟨Or.inl p.1,p.2⟩) bypass)
    · simpa only [erased] using (h u v (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  · rintro ⟨old,disconnected⟩ a b after route
    by_cases added : Endpoints u v a b
    · rcases added with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [erased] at route
        exact disconnected route
      · rw [erase_flip _ _ _,erased] at route
        exact disconnected ((connection undirected).symm route)
    · have retained : edge a b := after.elim id (fun h => (added h).elim)
      rw [commute_erase edge added] at route
      have merged := (insert_connection (erase_symm undirected a b) u v a b).mp route
      exact disconnected (merge_detects undirected (Or.inr (Walk.step retained rfl rfl))
        (fun _ _ h => connected_mono (fun _ _ p => p.1) h) merged (old a b retained))

def Active {n : Nat} (e : Fin n × Fin n) (w : Fin n → Bool) : Bool :=
  (DeletionDirectedInit.Test.vertices e.1 e.2).eval w

theorem active_truth {n : Nat} (e : Fin n × Fin n) (w : Fin n → Bool) :
    Active e w=true ↔ w e.1=false ∧ w e.2=false := by
  simp [Active,DeletionDirectedInit.Test.eval,Bool.and_eq_true]

def residual {n : Nat} (edge : Fin n → Fin n → Prop) (w : Fin n → Bool) (es : Edges n)
    (i j : Fin n) : Prop :=
  edge i j ∨ ∃ e∈es,Active e w=true ∧ Endpoints e.1 e.2 i j

theorem residual_cons {n : Nat} (edge : Fin n → Fin n → Prop) (w : Fin n → Bool)
    (e : Fin n × Fin n) (es : Edges n) :
    residual edge w (e::es)=residual (insertIf edge (Active e w) e.1 e.2) w es := by
  funext i j
  apply propext
  cases keep : Active e w <;> simp only [residual,keep,insertIf,Bool.false_eq_true,ite_false,ite_true,
    DeletionForestMerge.Insert,Endpoints,List.mem_cons]
  · constructor
    · rintro (old | ⟨f,(_ | later),impossible,_⟩)
      · exact Or.inl old
      · subst f
        rw [keep] at impossible
        cases impossible
      · exact Or.inr ⟨f,later,impossible,by assumption⟩
    · rintro (old | ⟨f,later,active,endpoints⟩)
      · exact Or.inl old
      · exact Or.inr ⟨f,Or.inr later,active,endpoints⟩
  · constructor
    · rintro (old | ⟨f,(rfl | later),active,endpoints⟩)
      · exact Or.inl (Or.inl old)
      · exact Or.inl (Or.inr endpoints)
      · exact Or.inr ⟨f,later,active,endpoints⟩
    · rintro ((old | added) | ⟨f,later,active,endpoints⟩)
      · exact Or.inl old
      · exact Or.inr ⟨e,Or.inl rfl,keep,added⟩
      · exact Or.inr ⟨f,Or.inr later,active,endpoints⟩

def Ordered {n : Nat} (es : Edges n) : Prop := es.Nodup ∧ ∀ e∈es,e.1<e.2

theorem later_distinct {n : Nat} {e f : Fin n × Fin n} (he : e.1<e.2) (hf : f.1<f.2)
    (different : f≠e) : ¬Endpoints e.1 e.2 f.1 f.2 := by
  rintro (⟨x,y⟩ | ⟨x,y⟩)
  · exact different (Prod.ext x y)
  · exact (Fin.lt_asymm he) (x ▸ y ▸ hf)

def scan {n : Nat} (r : Fin n → Fin n → Bool) (w : Fin n → Bool) : Edges n → Bool
  | [] => true
  | e::rest =>
    !(Active e w && r e.1 e.2) && scan (update r (Active e w) e.1 e.2) w rest

theorem scan_forest {n : Nat} (es : Edges n) (w : Fin n → Bool) (ordered : Ordered es)
    (r : Fin n → Fin n → Bool) (edge : Fin n → Fin n → Prop)
    (symm : ∀ a b,edge a b → edge b a) (fresh : ∀ e∈es,¬edge e.1 e.2)
    (meaning : ∀ a b,r a b=true ↔ Connected edge a b) :
    Forest edge ∧ scan r w es=true ↔ Forest (residual edge w es) := by
  induction es generalizing r edge with
  | nil =>
    have empty : residual edge w []=edge := by
      funext a b
      simp [residual]
    simp [scan,empty]
  | cons e rest ih =>
    obtain ⟨notRest,uniq⟩ := List.nodup_cons.mp ordered.1
    have head := fresh e List.mem_cons_self
    have later (f : Fin n × Fin n) (mem : f∈rest) := fresh f (List.mem_cons_of_mem e mem)
    have orderedRest : Ordered rest := ⟨uniq,fun f mem => ordered.2 f (List.mem_cons_of_mem e mem)⟩
    let keep := Active e w
    let next := insertIf edge keep e.1 e.2
    have noFuture : ∀ f∈rest,¬next f.1 f.2 := by
      intro f mem
      have diff : f≠e := fun eq => notRest (eq ▸ mem)
      have endpoints := later_distinct (ordered.2 e List.mem_cons_self) (orderedRest.2 f mem) diff
      change ¬insertIf edge keep e.1 e.2 f.1 f.2
      cases keep <;>
        first | exact later f mem | exact fun h => h.elim (later f mem) endpoints
    have step : Forest edge ∧ (!(keep && r e.1 e.2))=true ↔ Forest next := by
      change Forest edge ∧ (!(Active e w && r e.1 e.2))=true ↔
        Forest (insertIf edge (Active e w) e.1 e.2)
      generalize Active e w=bit
      cases bit
      · simp [insertIf]
      · simp only [Bool.true_and,Bool.not_eq_true',insertIf,ite_true]
        rw [insert_forest symm head]
        exact and_congr_right (fun _ => by
          constructor
          · intro no yes
            have result := (meaning _ _).mpr yes
            rw [no] at result
            cases result
          · intro disconnected
            cases h : r e.1 e.2
            · rfl
            · exact (disconnected ((meaning _ _).mp h)).elim)
    have restEquiv := ih orderedRest (update r keep e.1 e.2) next
      (insert_if_undirected symm keep e.1 e.2) noFuture
      (update_truth symm meaning keep e.1 e.2)
    rw [residual_cons,←restEquiv,scan,Bool.and_eq_true,←and_assoc,step]

def initial {n : Nat} (i j : Fin n) : Bool := decide (i=j)

def Live {n : Nat} (es : Edges n) (w : Fin n → Bool) (a b : Fin n) : Prop :=
  DeletionCliqueBudget.adjacent es a b ∧ w a=false ∧ w b=false

theorem residual_live {n : Nat} (es : Edges n) (w : Fin n → Bool) :
    residual (fun _ _ => False) w es=Live es w := by
  funext a b
  apply propext
  constructor
  · rintro (bad | ⟨⟨u,v⟩,mem,keep,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩)
    · exact bad.elim
    · exact ⟨Or.inl mem,(active_truth _ _).mp keep⟩
    · have value := (active_truth _ _).mp keep
      exact ⟨Or.inr mem,value.2,value.1⟩
  · rintro ⟨(ab | ba),left,right⟩
    · exact Or.inr ⟨(a,b),ab,by simp [Active,DeletionDirectedInit.Test.eval,left,right],Or.inl ⟨rfl,rfl⟩⟩
    · exact Or.inr ⟨(b,a),ba,by simp [Active,DeletionDirectedInit.Test.eval,left,right],Or.inr ⟨rfl,rfl⟩⟩

theorem valid_initial {n : Nat} (es : Edges n) (w : Fin n → Bool) (ordered : Ordered es) :
    scan initial w es=true ↔ Forest (Live es w) := by
  have emptyWalk {i j : Fin n} (path : Walk (fun _ _ => False) (fun _ => false) i j) : False := by
    induction path with
    | step e _ _ => exact e
    | append _ _ ih _ => exact ih
  have base (i j : Fin n) : initial i j=true ↔ Connected (fun _ _ => False) i j :=
    ⟨fun h => Or.inl (of_decide_eq_true h),fun h => h.elim (fun eq => decide_eq_true eq) (fun p => (emptyWalk p).elim)⟩
  have main := scan_forest es w ordered initial (fun _ _ => False) (fun _ _ p => p) (fun _ _ p => p) base
  rw [residual_live] at main
  exact ⟨fun h => main.mp ⟨fun _ _ p => p.elim,h⟩,fun h => (main.mpr h).2⟩

end NPFormal.DeletionForestValidity
