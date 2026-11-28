import DeletionWarshallCircuit
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionDirectedInit
open DeletionLogic DeletionWarshall DeletionWarshallCircuit GadgetSubstitution
open TightCoverBudget DeletionBidirectedView

inductive Test (m : Nat) where
  | arc (slot : Fin m)
  | vertices (u v : Fin m)

def Test.eval {m : Nat} (a : Test m) (w : Fin m → Bool) : Bool :=
  match a with
  | .arc i => !(w i)
  | .vertices u v => !(w u) && !(w v)

structure Job (n m : Nat) where
  edge : Fin n × Fin n
  check : Test m

def gate {m : Nat} (s : State m) (a : Test m) : Result s a.eval :=
  match a with
  | .arc i =>
    ⟨s,Keeps.same s,(input s i).neg,rfl,fun w => by simp [Test.eval,input_values]⟩
  | .vertices u v => by
    let r := calculate s .conj (input s u).neg (input s v).neg
    refine ⟨r.state,r.kept,r.bit,r.guard_eq,?_⟩
    intro w
    rw [r.bit_correct]
    simp [Gate.apply,Test.eval,input_values]

def mark {n m : Nat} (w : Fin m → Bool) (old : Matrix n Bool) : List (Job n m) → Matrix n Bool
  | [] => old
  | j::rest => mark w (put old j.edge (j.check.eval w)) rest

def initOn {n m : Nat} (s : State m) (old : Wires s n) (jobs : List (Job n m)) :
    Compiled s n (fun w => mark w (read s old w) jobs) :=
  match jobs with
  | [] => ⟨s,Keeps.same s,old,rfl,fun _ => rfl⟩
  | j::rest => by
    let r := gate s j.check
    let tail := initOn r.state (put (carry r.kept old) j.edge r.bit) rest
    refine ⟨tail.state,r.kept.trans tail.keeps,tail.matrix,tail.guard_eq.trans r.guard_eq,?_⟩
    intro w
    rw [tail.values,read_put,carry_read,r.bit_correct]
    rfl

def blank {n m : Nat} (s : State m) : Wires s n := fun _ _ => s.zero

def build {n m : Nat} (s : State m) (jobs : List (Job n m)) :
    Compiled s n (fun w => mark w (fun _ _ => false) jobs) := by
  let start := initOn s (blank s) jobs
  refine ⟨start.state,start.keeps,start.matrix,start.guard_eq,?_⟩
  intro w
  rw [start.values,show read s (blank (n:=n) s) w=fun _ _ => false by
    funext i j; exact s.zero_eval w]

def Allowed {n m : Nat} (jobs : List (Job n m)) (w : Fin m → Bool) (i j : Fin n) : Prop :=
  ∃ job∈jobs,job.edge=(i,j) ∧ job.check.eval w=true

theorem mark_spec {n m : Nat} (jobs : List (Job n m)) (nodup : (jobs.map Job.edge).Nodup)
    (w : Fin m → Bool) (old : Matrix n Bool) (i j : Fin n) :
    mark w old jobs i j=true ↔ ((i,j)∉jobs.map Job.edge ∧ old i j=true) ∨ Allowed jobs w i j := by
  induction jobs generalizing old with
  | nil => simp [mark,Allowed]
  | cons a rest ih =>
    obtain ⟨absent,remaining⟩ := List.nodup_cons.mp nodup
    rw [mark,ih remaining]
    by_cases hit : a.edge=(i,j)
    · have restAbsent : (i,j)∉rest.map Job.edge := hit ▸ absent
      have absentAllowed : ¬Allowed rest w i j := by
        rintro ⟨q,mem,equal,_⟩
        exact restAbsent (List.mem_map.mpr ⟨q,mem,equal⟩)
      have cases : Allowed (a::rest) w i j ↔ a.check.eval w=true := by
        constructor
        · rintro ⟨q,mem,equal,value⟩
          rcases List.mem_cons.mp mem with rfl|later
          · exact value
          · exact False.elim (absentAllowed ⟨q,later,equal,value⟩)
        · intro value
          exact ⟨a,List.mem_cons_self,hit,value⟩
      rw [cases,put,ite_eq_left hit.symm]
      simp [restAbsent,absentAllowed,hit]
    · have same : Allowed (a::rest) w i j ↔ Allowed rest w i j := by
        constructor
        · rintro ⟨q,mem,equal,value⟩
          rcases List.mem_cons.mp mem with rfl|later
          · exact False.elim (hit equal)
          · exact ⟨q,later,equal,value⟩
        · rintro ⟨q,mem,equal,value⟩
          exact ⟨q,List.mem_cons_of_mem _ mem,equal,value⟩
      simp [hit,Ne.symm hit,put,same]

theorem base_truth {n m : Nat} (jobs : List (Job n m)) (nodup : (jobs.map Job.edge).Nodup)
    (w : Fin m → Bool) (i j : Fin n) :
    mark w (fun _ _ => false) jobs i j=true ↔ Allowed jobs w i j := by
  rw [mark_spec _ nodup]
  simp

theorem walk_map {V : Type} {arc dst : V → V → Prop} {cut cut' : V → Bool}
    (translate : ∀ i j,arc i j → cut i=false → cut j=false → dst i j ∧ cut' i=false ∧ cut' j=false)
    {i j : V} (path : Walk arc cut i j) : Walk dst cut' i j := by
  induction path with
  | @step i j edge left right =>
    obtain ⟨present,a,b⟩ := translate i j edge left right
    exact Walk.step present a b
  | append _ _ left right => exact Walk.append left right

def vertexJobs {n : Nat} (arcs : Edges n) : List (Job n n) :=
  arcs.map (fun e => ⟨e,.vertices e.1 e.2⟩)

def arcJobs {n : Nat} (arcs : Edges n) : List (Job n arcs.length) :=
  (List.finRange arcs.length).map (fun i => ⟨arcs.get i,.arc i⟩)

theorem vertex_order {n : Nat} (arcs : Edges n) : (vertexJobs arcs).map Job.edge=arcs := by
  simp [vertexJobs,List.map_map,Function.comp_def]

theorem arc_order {n : Nat} (arcs : Edges n) : (arcJobs arcs).map Job.edge=arcs := by
  simp only [arcJobs,List.map_map,Function.comp_def]
  rw [List.finRange,List.map_ofFn]
  exact List.ofFn_getElem

theorem vertex_live {n : Nat} (arcs : Edges n) (w : Fin n → Bool) (i j : Fin n) :
    Allowed (vertexJobs arcs) w i j ↔ (i,j)∈arcs ∧ w i=false ∧ w j=false := by
  constructor
  · rintro ⟨job,member,key,value⟩
    obtain ⟨e,found,rfl⟩ := List.mem_map.mp member
    change e=(i,j) at key
    subst e
    exact ⟨found,by simpa [Test.eval,Bool.and_eq_true] using value⟩
  · rintro ⟨member,left,right⟩
    exact ⟨⟨(i,j),.vertices i j⟩,List.mem_map.mpr ⟨(i,j),member,rfl⟩,rfl,by simp [Test.eval,left,right]⟩

def ArcPresent {n : Nat} (arcs : Edges n) (w : Fin arcs.length → Bool) (i j : Fin n) : Prop :=
  ∃ k : Fin arcs.length,arcs.get k=(i,j) ∧ w k=false

theorem arc_live {n : Nat} (arcs : Edges n) (w : Fin arcs.length → Bool) (i j : Fin n) :
    Allowed (arcJobs arcs) w i j ↔ ArcPresent arcs w i j := by
  constructor
  · rintro ⟨job,member,key,good⟩
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp member
    exact ⟨k,key,by simpa [Test.eval] using good⟩
  · rintro ⟨k,key,on⟩
    exact ⟨⟨arcs.get k,.arc k⟩,List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩,key,by simp [Test.eval,on]⟩

theorem vertex_acyclic {n : Nat} (arcs : Edges n) (w : Fin n → Bool) :
    Acyclic (Allowed (vertexJobs arcs) w) (fun _ => false) ↔ Acyclic (fun i j => (i,j)∈arcs) w := by
  constructor
  · intro rhs i path
    exact rhs i (walk_map (fun a b arc left right => ⟨(vertex_live arcs w a b).mpr ⟨arc,left,right⟩,rfl,rfl⟩) path)
  · intro rhs i path
    exact rhs i (walk_map (fun a b arc _ _ => (vertex_live arcs w a b).mp arc) path)

theorem arc_acyclic {n : Nat} (arcs : Edges n) (w : Fin arcs.length → Bool) :
    Acyclic (Allowed (arcJobs arcs) w) (fun _ => false) ↔ Acyclic (ArcPresent arcs w) (fun _ => false) := by
  constructor
  · intro rhs i path
    exact rhs i (walk_map (fun a b arc _ _ => ⟨(arc_live arcs w a b).mpr arc,rfl,rfl⟩) path)
  · intro rhs i path
    exact rhs i (walk_map (fun a b arc _ _ => ⟨(arc_live arcs w a b).mp arc,rfl,rfl⟩) path)

end NPFormal.DeletionDirectedInit
