import Scopes
import SatCutSimple
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SquareBlock
open HardPathGraph HardPathCuts IntegerSums CutPathPlan

variable {n : Nat}

def prev (i : Fin n) : Fin (n+3) := Fin.castAdd 3 i
def port (n : Nat) (i : Fin 3) : Fin (n+3) := Fin.natAdd n i

def spoke (v : Fin n) (i : Fin 3) : CutBridge.Edge (n+3) :=
  ⟨prev v,port n i,Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩

def edges (e : CutBridge.Edge n) (neg : Bool) : List (CutBridge.Edge (n+3)) :=
  let v := spoke e.second 2
  let cu : CutBridge.Edge (n+3) := ⟨port n 0,port n 1,by
    change n+0 < n+1
    omega⟩
  let far : CutBridge.Edge (n+3) := if neg then ⟨port n 1,port n 2,by
    change n+1 < n+2
    omega⟩ else ⟨port n 0,port n 2,by
    change n+0 < n+2
    omega⟩
  [spoke e.first 0,spoke e.second (if neg then 0 else 1), cu, far, v]

def take (w : Fin (n+3) → Bool) : Fin n → Bool := fun i => w (prev i)

def localBits (b neg : Bool) (j : Fin 3) : Bool :=
  if j.val = 0 then b != neg else if j.val = 1 then b == neg else !b

/-- Branch before reading the reference bit. Otherwise even reading an old
    position can recursively evaluate both the prefix and its reference. -/
def fill (b : Fin n) (neg : Bool) (w : Fin n → Bool) (j : Fin (n+3)) : Bool :=
  if h : j.val < n then w ⟨j.val,h⟩
  else localBits (w b) neg ⟨j.val-n,by omega⟩

@[simp] theorem take_fill (b : Fin n) (neg : Bool) (w : Fin n → Bool) :
    take (fill b neg w) = w := by
  funext i
  simp [take,prev,fill]

theorem complete (b : Fin n) (neg : Bool) (w : Fin (n+3) → Bool) :
    fill b neg (take w) = w ↔
      w (port n 0) = (take w b != neg) ∧ w (port n 1) = (take w b == neg) ∧
        w (port n 2) = !(take w b) := by
  have on (j : Fin 3) : fill b neg (take w) (port n j) = localBits (take w b) neg j := by
    simp [fill,port,Nat.not_lt_of_ge (Nat.le_add_right n j.val)]
  constructor
  · intro h
    exact ⟨(congrFun h _).symm.trans (on 0),(congrFun h _).symm.trans (on 1),
      (congrFun h _).symm.trans (on 2)⟩
  · rintro ⟨c,u,v⟩
    funext j
    refine Fin.addCases (motive:=fun k => fill b neg (take w) k = w k) ?_ ?_ j
    · intro i
      exact congrFun (take_fill b neg (take w)) i
    · intro i
      have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases cases with rfl|rfl|rfl
      · exact (on 0).trans c.symm
      · exact (on 1).trans u.symm
      · exact (on 2).trans v.symm

def top (neg a b : Bool) : Int := link a (b != neg) + 4

theorem cast_link (a b : Bool) : link a b = (AtlasScopes.cut a b : Int) := by
  cases a <;> cases b <;> decide

theorem local_score (e : CutBridge.Edge n) (neg : Bool) (w : Fin (n+3) → Bool) :
    edgeScore (edges e neg) w =
      ((AtlasScopes.square neg (take w e.second) (w (port n 0)) (w (port n 1)) (w (port n 2)) +
        AtlasScopes.cut (take w e.first) (w (port n 0)) : Nat) : Int) := by
  have rev (a b : Bool) : AtlasScopes.cut a b = AtlasScopes.cut b a := by
    cases a <;> cases b <;> decide
  cases neg <;> simp [edges,edgeScore,total,spoke,take,cast_link,AtlasScopes.square]
  · rw [rev (w (port n 1)) (w (port n 0)), rev (w (port n 2)) (w (prev e.second))]
    ac_rfl
  · rw [rev (w (port n 2)) (w (prev e.second))]
    ac_rfl

theorem exact_block (e : CutBridge.Edge n) (neg : Bool) (w : Fin (n+3) → Bool) :
    edgeScore (edges e neg) w ≤ top neg (take w e.first) (take w e.second) ∧
    (edgeScore (edges e neg) w = top neg (take w e.first) (take w e.second) ↔
      fill e.second neg (take w) = w) := by
  rw [local_score,top,cast_link,Int.add_comm,complete]
  have h := AtlasScopes.square_fiber (take w e.first) (take w e.second) neg
    (w (port n 0)) (w (port n 1)) (w (port n 2))
  dsimp only at h
  constructor
  · omega
  · apply Iff.trans _ h.2
    omega

theorem keep (old : List (CutBridge.Edge n)) (w : Fin (n+3) → Bool) (h : n ≤ n+3) :
    edgeScore (old.map (keptEdge h)) w = edgeScore old (take w) := by
  simp [edgeScore,total,List.map_map,Function.comp_def,keptEdge,retained,take,prev] <;> rfl

def put (p : Plan n) (e : CutBridge.Edge n) (neg : Bool) : Plan n :=
  let step := keptEdge p.contains e
  let h : p.dim ≤ p.dim+3 := Nat.le_add_right _ _
  let includes := Nat.le_trans p.contains h
  { dim := p.dim+3
    contains := includes
    edges := p.edges.map (keptEdge h) ++ edges step neg
    maximum := fun w => p.maximum w + top neg (w e.first) (w e.second)
    extend := fun w => fill step.second neg (p.extend w)
    projects := fun w => by
      change project p.contains (take (fill step.second neg (p.extend w)))=w
      rw [take_fill,p.projects]
    exact := fun w => by
      let x := project p.contains (take w)
      let best := top neg (x e.first) (x e.second)
      have past : edgeScore p.edges (take w) ≤ p.maximum x ∧
          (edgeScore p.edges (take w) = p.maximum x ↔ p.extend x = take w) := p.exact _
      have last : edgeScore (edges step neg) w ≤ best ∧
          (edgeScore (edges step neg) w = best ↔ fill step.second neg (take w) = w) :=
        exact_block step neg w
      rw [edgeScore_append,keep]
      change edgeScore p.edges (take w) + edgeScore (edges step neg) w ≤ p.maximum x + best ∧
        (edgeScore p.edges (take w) + edgeScore (edges step neg) w = p.maximum x + best ↔
          fill step.second neg (p.extend x) = w)
      refine ⟨Int.add_le_add past.1 last.1,?_⟩
      constructor
      · intro score
        exact (congrArg (fill step.second neg) (past.2.mp (by omega))).trans (last.2.mp (by omega))
      · intro eq
        have mid := congrArg take eq
        rw [take_fill] at mid
        rw [past.2.mpr mid, last.2.mpr (by rw [← mid]; exact eq)] }

end NPFormal.SquareBlock
