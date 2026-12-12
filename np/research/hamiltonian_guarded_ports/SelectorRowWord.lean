import SelectorWalk
import SelectorGraph

namespace NPFormal.SelectorRowWord

open SelectorLabels SelectorGraph SelectorWalk

abbrev EmittedEdge {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (u v : Vertex p k) : Prop :=
  adjacent pairs outside (label u) (label v) = true

/-- The selected row goes forward. Each other row goes backward and
    consumes both of its negative unary ports. -/
def rowVertices {p k : Nat} (chosen i : Fin p) : List (Vertex p k) :=
  let r := Vertex.row (k:=k) i
  if i=chosen then [r 0,r 1,r 2,r 3,r 4,r 5,r 6,r 7]
  else [r 7,r 6,r 5,.port i true,r 4,r 3,r 2,.port i false,r 1,r 0]

def rowBlock {p k : Nat} (chosen i : Fin p) : List (Vertex p k) :=
  rowVertices chosen i ++ [.connector i.succ]

def InRowBlock {p k : Nat} (chosen i : Fin p) (v : Vertex p k) : Prop :=
  match v with
  | .connector c => c=i.succ
  | .row j _ => j=i
  | .port j _ => j=i ∧ i≠chosen
  | .exterior _ => False

theorem rowBlock_mem {p k : Nat} (chosen i : Fin p) (v : Vertex p k) :
    v ∈ rowBlock chosen i ↔ InRowBlock chosen i v := by
  cases v with
  | connector c => by_cases same : i=chosen <;> simp [rowBlock,rowVertices,InRowBlock,same]
  | row j s =>
    have slots : ∀ s : Fin 8, s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 := by decide
    rcases slots s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      by_cases same : i=chosen <;> simp [rowBlock,rowVertices,InRowBlock,same]
  | port j leave =>
    cases leave <;> by_cases same : i=chosen <;> simp [rowBlock,rowVertices,InRowBlock,same]
  | exterior u => by_cases same : i=chosen <;> simp [rowBlock,rowVertices,InRowBlock,same]

theorem rowBlock_nodup {p k : Nat} (chosen i : Fin p) : (rowBlock (k:=k) chosen i).Nodup := by
  by_cases same : i=chosen <;> simp [rowBlock,rowVertices,same]

private theorem common_row {p k : Nat} (chosen i j : Fin p) (v : Vertex p k)
    (first : v ∈ rowBlock chosen i) (second : v ∈ rowBlock chosen j) : i=j := by
  have a := (rowBlock_mem chosen i v).mp first
  have b := (rowBlock_mem chosen j v).mp second
  cases v with
  | connector c =>
    have both : i.succ=j.succ := a.symm.trans b
    have values := congrArg Fin.val both
    change i.val+1=j.val+1 at values
    exact Fin.ext (by omega)
  | row k _ => exact a.symm.trans b
  | port k _ => exact a.1.symm.trans b.1
  | exterior _ => exact a.elim

def rowsFrom {p k : Nat} (chosen : Fin p) (start : Nat) : List (Vertex p k) :=
  if inside : start<p then
    rowBlock chosen ⟨start,inside⟩ ++ rowsFrom chosen (start+1)
  else []
termination_by p-start
decreasing_by all_goals omega

theorem rowsFrom_mem {p k : Nat} (chosen : Fin p) (start : Nat) (v : Vertex p k) :
    v ∈ rowsFrom chosen start ↔ ∃ i : Fin p, start≤i.val ∧ v ∈ rowBlock chosen i := by
  by_cases inside : start<p
  · rw [rowsFrom,dite_eq_left inside,List.mem_append]
    constructor
    · rintro (here | later)
      · exact ⟨⟨start,inside⟩,Nat.le_refl _,here⟩
      · obtain ⟨i,index,hit⟩ := (rowsFrom_mem chosen (start+1) v).mp later
        exact ⟨i,by omega,hit⟩
    · rintro ⟨i,afterStart,hit⟩
      by_cases same : i.val=start
      · exact Or.inl ((Fin.ext same : i = ⟨start,inside⟩) ▸ hit)
      · exact Or.inr ((rowsFrom_mem chosen (start+1) v).mpr ⟨i,by omega,hit⟩)
  · rw [rowsFrom,dite_eq_right inside]
    constructor
    · simp
    · rintro ⟨i,index,_⟩
      have := i.isLt
      omega
termination_by p-start
decreasing_by all_goals omega

theorem rowsFrom_nodup {p k : Nat} (chosen : Fin p) (start : Nat) :
    (rowsFrom (k:=k) chosen start).Nodup := by
  by_cases inside : start<p
  · rw [rowsFrom,dite_eq_left inside]
    apply List.nodup_append.mpr
    refine ⟨rowBlock_nodup chosen _,rowsFrom_nodup chosen (start+1),?_⟩
    intro u here v later same
    subst v
    obtain ⟨j,index,hit⟩ := (rowsFrom_mem chosen (start+1) u).mp later
    have owners := common_row chosen ⟨start,inside⟩ j u here hit
    have values := congrArg Fin.val owners
    change start=j.val at values
    omega
  · simp [rowsFrom,inside]
termination_by p-start
decreasing_by all_goals omega

theorem edge_in_block {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (i : Fin p) {u v : Vertex p k}
    (mem : (u,v) ∈ pairArcs pairs i) : EmittedEdge pairs outside u v :=
  (adjacent_roles pairs outside u v).mpr
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,mem⟩))

theorem row_walk {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (chosen i : Fin p) :
    WalkBetween (EmittedEdge pairs outside) (.connector i.castSucc) (rowVertices chosen i)
      (.connector i.succ) := by
  by_cases same : i=chosen
  all_goals simp only [rowVertices,same,ite_true,ite_false,WalkBetween]
  all_goals
    repeat' first
      | apply And.intro
      | exact edge_in_block pairs outside i (by simp [pairArcs,same])

/-- Traverse the remaining row chain and take the selected entry arc. -/
theorem rows_walk {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (chosen : Fin p) (start : Nat) (room : start≤p) :
    WalkBetween (EmittedEdge pairs outside) (.connector ⟨start,by omega⟩)
      (rowsFrom chosen start) (.port chosen false) := by
  by_cases inside : start<p
  · rw [rowsFrom,dite_eq_left inside]
    let i : Fin p := ⟨start,inside⟩
    have suffix := rows_walk pairs outside chosen (start+1) (by omega)
    have joined := join (row_walk pairs outside chosen i) suffix
    simpa [rowBlock,List.append_assoc,i] using joined
  · rw [rowsFrom,dite_eq_right inside]
    have terminal : (⟨start,by omega⟩ : Fin (p+1)) = Fin.last p := Fin.ext (by
      change start=p
      omega)
    change EmittedEdge pairs outside (.connector ⟨start,by omega⟩) (.port chosen false)
    rw [terminal]
    exact edge_in_block pairs outside chosen (by simp [pairArcs])
termination_by p-start
decreasing_by all_goals omega

end NPFormal.SelectorRowWord
