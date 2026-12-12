import WalkComponents
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OrderedEdgeConnectivity
open WalkComponents (Connected)
open FiniteRegions (card)

abbrev Edge (n : Nat) := Fin n × Fin n
abbrev Labels (n : Nat) := Fin n → Fin n

def adjacent {n : Nat} (edges : List (Edge n)) (u v : Fin n) : Bool :=
  edges.contains (u,v) || edges.contains (v,u)

theorem symmetric {n : Nat} (edges : List (Edge n)) (u v : Fin n) :
    adjacent edges u v=adjacent edges v u := Bool.or_comm _ _

def connect {n : Nat} (labels : Labels n) (e : Edge n) : Labels n :=
  fun v => if labels v=labels e.1 then labels e.2 else labels v

theorem connect_same {n : Nat} (labels : Labels n) (e : Edge n) (same : labels e.1=labels e.2) :
    connect labels e=labels := by
  funext v
  by_cases h : labels v=labels e.1 <;> simp [connect,h,same.symm]

theorem connect_ends {n : Nat} (labels : Labels n) (e : Edge n) :
    connect labels e e.1=connect labels e e.2 := by
  by_cases same : labels e.1=labels e.2
  · rw [connect_same _ _ same]
    exact same
  · simp [connect,Ne.symm same]

theorem added_edge {n : Nat} (edges : List (Edge n)) (e : Edge n) (u v : Fin n) :
    adjacent (edges++[e]) u v=true ↔ adjacent edges u v=true ∨
      (u=e.1 ∧ v=e.2) ∨ (u=e.2 ∧ v=e.1) := by
  obtain ⟨a,b⟩ := e
  simp only [adjacent,Bool.or_eq_true,List.contains_iff_mem,List.mem_append,List.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ((old | forward) | (other | back))
    · exact Or.inl (Or.inl old)
    · exact Or.inr (Or.inl forward)
    · exact Or.inl (Or.inr other)
    · exact Or.inr (Or.inr ⟨back.2,back.1⟩)
  · rintro ((old | other) | (forward | back))
    · exact Or.inl (Or.inl old)
    · exact Or.inr (Or.inl other)
    · exact Or.inl (Or.inr forward)
    · exact Or.inr (Or.inr ⟨back.2,back.1⟩)

theorem added_keeps {n : Nat} (edges : List (Edge n)) (e : Edge n) {u v : Fin n}
    (path : Connected (adjacent edges) u v) : Connected (adjacent (edges++[e])) u v := by
  induction path with
  | self _ => exact .self _
  | edge h => exact .edge ((added_edge _ _ _ _).mpr (Or.inl h))
  | join _ _ first last => exact .join first last

theorem connect_correct {n : Nat} (edges : List (Edge n)) (e : Edge n) (labels : Labels n)
    (ok : ∀ u v,labels u=labels v ↔ Connected (adjacent edges) u v) (u v : Fin n) :
    connect labels e u=connect labels e v ↔ Connected (adjacent (edges++[e])) u v := by
  have byOld (u v : Fin n) (same : labels u=labels v) := added_keeps edges e ((ok u v).mp same)
  have added : Connected (adjacent (edges++[e])) e.1 e.2 :=
    .edge ((added_edge edges e _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  constructor
  · intro same
    by_cases atU : labels u=labels e.1 <;> by_cases atV : labels v=labels e.1
    · exact byOld u v (atU.trans atV.symm)
    · have h : labels e.2=labels v := by simpa [connect,atU,atV] using same
      exact .join (byOld u e.1 atU) (.join added (byOld e.2 v h))
    · have h : labels u=labels e.2 := by simpa [connect,atU,atV] using same
      exact .join (byOld u e.2 h) (.join (WalkComponents.reverse (symmetric _) added) (byOld e.1 v atV.symm))
    · exact byOld u v (by simpa [connect,atU,atV] using same)
  · intro path
    induction path with
    | self _ => rfl
    | edge h =>
      rcases (added_edge edges e _ _).mp h with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have same := (ok _ _).mpr (Connected.edge old)
        unfold connect
        rw [same]
      · exact connect_ends labels e
      · exact (connect_ends labels e).symm
    | join _ _ first last => exact first.trans last

def initial (n : Nat) : Labels n := id

theorem initial_correct (n : Nat) (u v : Fin n) :
    initial n u=initial n v ↔ Connected (adjacent []) u v := by
  refine ⟨fun h => ?_,?_⟩
  · have same : u=v := h
    subst v
    exact .self _
  ·
    intro path
    induction path with
    | self _ => rfl
    | edge h => cases h
    | join _ _ first last => exact first.trans last

theorem fold_correct {n : Nat} (new old : List (Edge n)) (labels : Labels n)
    (ok : ∀ u v,labels u=labels v ↔ Connected (adjacent old) u v) (u v : Fin n) :
    new.foldl connect labels u=new.foldl connect labels v ↔ Connected (adjacent (old++new)) u v := by
  induction new generalizing old labels with
  | nil => simpa only [List.foldl_nil,List.append_nil] using ok u v
  | cons e rest ih =>
    have next := ih (old++[e]) (connect labels e) (connect_correct old e labels ok)
    simpa only [List.foldl_cons,List.append_assoc,List.singleton_append] using next

theorem labels_correct {n : Nat} (edges : List (Edge n)) (u v : Fin n) :
    edges.foldl connect (initial n) u=edges.foldl connect (initial n) v ↔ Connected (adjacent edges) u v :=
  fold_correct edges [] (initial n) (initial_correct n) u v

end NPFormal.OrderedEdgeConnectivity
