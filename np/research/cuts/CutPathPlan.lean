import HardPathGraph
import SignedCut
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CutPathPlan
open IntegerSums HardPathCuts HardPathGraph

def retained {n m : Nat} (h : n≤m) (i : Fin n) : Fin m :=
  ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩

def project {n m : Nat} (h : n≤m) (w : Fin m → Bool) : Fin n → Bool := fun i => w (retained h i)

structure Plan (n : Nat) where
  dim : Nat
  contains : n≤dim
  edges : List (CutBridge.Edge dim)
  maximum : (Fin n → Bool) → Int
  extend : (Fin n → Bool) → Fin dim → Bool
  projects : ∀ w,project contains (extend w)=w
  exact : ∀ w,edgeScore edges w≤maximum (project contains w) ∧
    (edgeScore edges w=maximum (project contains w) ↔ extend (project contains w)=w)

def start (n : Nat) : Plan n where
  dim := n
  contains := Nat.le_refl _
  edges := []
  maximum := fun _ => 0
  extend := id
  projects _ := rfl
  exact w := ⟨Int.le_refl _,by
    have same : project (Nat.le_refl n) w=w := funext fun i => congrArg w (Fin.ext rfl)
    exact ⟨fun _ => same,fun _ => rfl⟩⟩

def keptEdge {n m : Nat} (h : n≤m) (e : CutBridge.Edge n) : CutBridge.Edge m :=
  ⟨retained h e.first,retained h e.second,e.ordered⟩

def putDirect {n : Nat} (p : Plan n) (e : CutBridge.Edge n) : Plan n where
  dim := p.dim
  contains := p.contains
  edges := p.edges ++ [keptEdge p.contains e]
  maximum w := p.maximum w+link (w e.first) (w e.second)
  extend := p.extend
  projects := p.projects
  exact w := by
    have h := p.exact w
    rw [edgeScore_append]
    have eScore : edgeScore [keptEdge p.contains e] w =
        link (project p.contains w e.first) (project p.contains w e.second) := by
      simp [edgeScore,total,project,keptEdge]
    rw [eScore]
    refine ⟨Int.add_le_add_right h.1 _,?_⟩
    exact ⟨fun eq => h.2.mp (by omega),fun eq => by rw [h.2.mpr eq]⟩

theorem keep_score {n : Nat} (p : Nat) (negative : Bool) (edges : List (CutBridge.Edge n))
    (w : Fin (dimension n p negative) → Bool) (h : n≤dimension n p negative) :
    edgeScore (edges.map (keptEdge h)) w=edgeScore edges (restrict p negative w) := by
  simp [edgeScore,total,List.map_map,Function.comp_def,keptEdge,retained,restrict,old] <;> rfl

def putBundle {n : Nat} (p : Plan n) (paths : Nat) (enough : 2≤paths)
    (e : CutBridge.Edge n) (negative : Bool) : Plan n :=
  let a := retained p.contains e.first
  let b := retained p.contains e.second
  let covers : p.dim≤dimension p.dim paths negative := by
    change p.dim≤p.dim+1+paths*insideWidth negative
    omega
  let monotone := Nat.le_trans p.contains covers
  { dim := dimension p.dim paths negative
    contains := monotone
    edges := p.edges.map (keptEdge covers) ++ HardPathGraph.edges paths negative a b
    maximum := fun w => p.maximum w+ideal (p:=paths) negative (w e.first) (w e.second)
    extend := fun w => extension paths negative b (p.extend w)
    projects := fun w => by
      change project p.contains (restrict paths negative (extension paths negative b (p.extend w)))=w
      rw [restrict_extension,p.projects]
    exact := fun w => by
      let prev := restrict paths negative w
      let x := project p.contains prev
      have prior := p.exact prev
      have block := graph_exact negative a b w enough
      let top := ideal (p:=paths) negative (x e.first) (x e.second)
      have aCap : edgeScore p.edges prev≤p.maximum x := prior.1
      have bCap : edgeScore (HardPathGraph.edges paths negative a b) w≤top := block.1
      have priorExact : edgeScore p.edges prev=p.maximum x ↔ p.extend x=prev := prior.2
      have blockExact : edgeScore (HardPathGraph.edges paths negative a b) w=top ↔
          extension paths negative b prev=w := block.2
      have same : project monotone w=x := rfl
      rw [edgeScore_append,keep_score,same]
      change edgeScore p.edges prev+edgeScore (HardPathGraph.edges paths negative a b) w ≤
        p.maximum x+top ∧
        (edgeScore p.edges prev+edgeScore (HardPathGraph.edges paths negative a b) w =
          p.maximum x+top ↔ extension paths negative b (p.extend x)=w)
      refine ⟨Int.add_le_add aCap bCap,?_⟩
      constructor
      · intro score
        have firstEq : p.extend x=prev := priorExact.mp (by omega)
        have secondEq := blockExact.mp (by omega)
        exact (congrArg (extension paths negative b) firstEq).trans secondEq
      · intro eq
        have mid := congrArg (restrict paths negative) eq
        rw [restrict_extension] at mid
        change p.extend x=prev at mid
        have firstEq := priorExact.mpr mid
        have secondEq := blockExact.mpr (by rw [← mid]; exact eq)
        omega }

inductive Job (n : Nat)
  | direct (e : CutBridge.Edge n)
  | bundle (e : CutBridge.Edge n) (negative : Bool)

def jobScore {n : Nat} (paths : Nat) (word : Fin n → Bool) : Job n → Int
  | .direct e => link (word e.first) (word e.second)
  | .bundle e negative => ideal (p:=paths) negative (word e.first) (word e.second)

def jobVertices {n : Nat} (paths : Nat) : Job n → Nat
  | .direct _ => 0
  | .bundle _ neg => 1+paths*insideWidth neg

def jobEdges {n : Nat} (paths : Nat) : Job n → Nat
  | .direct _ => 1
  | .bundle _ neg => 1+paths*HardPathCuts.length neg

def next {n : Nat} (paths : Nat) (enough : 2≤paths) (p : Plan n) : Job n → Plan n
  | .direct e => putDirect p e
  | .bundle e neg => putBundle p paths enough e neg

theorem next_dimensions {n : Nat} (paths : Nat) (enough : 2≤paths) (p : Plan n) (job : Job n) :
    (next paths enough p job).dim=p.dim+jobVertices paths job ∧
      (next paths enough p job).edges.length=p.edges.length+jobEdges paths job := by
  cases job
  · simp [next,putDirect,jobVertices,jobEdges]
  · simp [next,putBundle,jobVertices,jobEdges,edges_count,Nat.add_assoc]

theorem next_maximum {n : Nat} (paths : Nat) (enough : 2≤paths) (p : Plan n) (job : Job n) (w : Fin n → Bool) :
    (next paths enough p job).maximum w=p.maximum w+jobScore paths w job := by
  cases job <;> rfl

def build {n : Nat} (paths : Nat) (enough : 2≤paths) (p : Plan n) : List (Job n) → Plan n
  | [] => p
  | job::rest => build paths enough (next paths enough p job) rest

theorem build_dimensions {n : Nat} (paths : Nat) (enough : 2≤paths) (p : Plan n) (jobs : List (Job n)) :
    (build paths enough p jobs).dim=p.dim+(jobs.map (jobVertices paths)).sum ∧
      (build paths enough p jobs).edges.length=p.edges.length+(jobs.map (jobEdges paths)).sum := by
  induction jobs generalizing p with
  | nil => simp [build]
  | cons g gs ih =>
    have h := ih (next paths enough p g)
    have size := next_dimensions paths enough p g
    simpa [build,size.1,size.2,Nat.add_assoc] using h

theorem build_maximum {n : Nat} (paths : Nat) (enough : 2≤paths) (p : Plan n) (jobs : List (Job n)) (w : Fin n → Bool) :
    (build paths enough p jobs).maximum w=p.maximum w+total jobs (jobScore paths w) := by
  induction jobs generalizing p with
  | nil => simp [build,total]
  | cons g gs ih =>
    have h := ih (next paths enough p g)
    simpa [build,next_maximum,total,Int.add_assoc] using h

end NPFormal.CutPathPlan
