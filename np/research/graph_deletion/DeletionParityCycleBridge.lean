import DeletionCycleIncidence
import DeletionCycleAttach
import DeletionParityReach
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionParityCycleBridge
open DeletionCycleSearch DeletionCycleGraph DeletionWalkWords DeletionSimpleCycle DeletionCycleIncidence
open DeletionCycleMasks (residual retained_mem hit_iff)
open DeletionParityWalk

def phase (b : Bool) (length : Nat) : Bool := if length%2=0 then b else !b

theorem phase_add (b : Bool) (a c : Nat) : phase (phase b a) c=phase b (a+c) := by
  unfold phase
  by_cases left : a%2=0 <;> by_cases right : c%2=0
  · have even : (a+c)%2=0 := by omega
    simp [left,right,even]
  · have odd : (a+c)%2≠0 := by omega
    simp [left,right,odd]
  · have odd : (a+c)%2≠0 := by omega
    simp [left,right,odd]
  · have even : (a+c)%2=0 := by omega
    simp [left,right,even]

theorem lift_trail {n m : Nat} {out : Neighbors n m} {arc : Fin n → Fin n → Prop}
    (labels : ∀ a h,h∈out a → arc a h.1) {a b : Fin n} {xs : List (Hop n m)} (walk : Trail out a xs b)
    (bit : Bool) : Joined arc (port a bit) (port b (phase bit xs.length)) := by
  induction walk generalizing bit with
  | nil a => exact Or.inl rfl
  | @step a b h rest there travel ih =>
    have first := join_step (labels _ _ there) bit
    have tail := ih (!bit)
    have joined := joined_trans first tail
    have matchPhase : phase (!bit) rest.length=phase bit ((h::rest).length) := by
      change phase (phase bit 1) rest.length=phase bit (rest.length+1)
      rw [phase_add,Nat.add_comm 1 rest.length]
    rwa [matchPhase] at joined

theorem lower_path {n m : Nat} {out : Neighbors n m} {arc : Fin n → Fin n → Prop}
    (labels : ∀ a b,arc a b → ∃ j,(b,j)∈out a) {a b : Fin (2*n)} (walk : Path arc a b) :
    ∃ xs,Trail out (vertex a) xs (vertex b) ∧ phase (parity a) xs.length=parity b := by
  induction walk with
  | @step a b step _ _ =>
    obtain ⟨j,real⟩ := labels _ _ step.1
    refine ⟨[(vertex b,j)],Trail.step real (Trail.nil _),?_⟩
    have opposite := step.2
    cases ha : parity a <;> cases hb : parity b <;> simp_all [phase]
  | append _ _ left right =>
    obtain ⟨x,one,px⟩ := left
    obtain ⟨y,two,py⟩ := right
    refine ⟨x++y,append one two,?_⟩
    rwa [List.length_append,←phase_add,px]

theorem no_odd_iff {n m : Nat} (out : Neighbors n m) (arc : Fin n → Fin n → Prop)
    (labels : ∀ a b,arc a b → ∃ j,(b,j)∈out a) (forget : ∀ a h,h∈out a → arc a h.1) :
    (¬ClosedWith out (fun k => k%2≠0)) ↔ Separated arc := by
  constructor
  · intro noClosed a walk
    obtain ⟨xs,projected,par⟩ := lower_path labels walk
    simp only [vertex_port] at projected
    simp only [parity_port] at par
    have odd : xs.length%2≠0 := by
      intro even
      simp [phase,even] at par
    exact noClosed ⟨a,xs,projected,odd⟩
  · rintro separated ⟨a,xs,closed,odd⟩
    have path := lift_trail forget closed false
    have flip : phase false xs.length=true := by simp [phase,odd]
    rw [flip] at path
    rcases path with equal | walk
    · have impossible := congrArg parity equal
      simp at impossible
    · exact separated a walk

theorem rooted_odd {n m : Nat} (out : Neighbors n m) (clean : Loopless out) :
    Rooted out (qualified .odd) ↔ ClosedWith out (fun k => k%2≠0) := by
  constructor
  · rintro ⟨p,h,good,edge,back,len⟩
    exact closed_of_rooted out _ ⟨p,h,good,edge,back,len.2 rfl⟩
  · intro complete
    obtain ⟨p,h,good,edge,back,odd⟩ := rooted_of_closed out _ odd_positive odd_split complete
    have size : 2≤p.hops.length+1 := rooted_length clean edge back
    have three : 3≤p.hops.length+1 := by omega
    exact ⟨p,h,good,edge,back,by simp [qualified,directed,three,odd]⟩

theorem edge_matches {n : Nat} (es : Edges n) (w : Fin n → Bool) (a b : Fin n) :
    (∃ j,(b,j)∈residual (adjacency .odd es) .odd w a) ↔ DeletionParityGraph.Live es w a b :=
  undirected_link .odd es rfl w a b

theorem odd {n : Nat} (es : Edges n) (distinct : ∀ a : Fin n,(a,a)∉es) (w : Fin n → Bool) :
    DeletionCycleCNF.HitsCycles .odd es w ↔ DeletionFan.Bipartite (DeletionCliqueBudget.adjacent es) w := by
  let live := residual (adjacency .odd es) .odd w
  have clean : Loopless live := fun a h present =>
    no_loops .odd es distinct a h ((retained_mem _ _ _ _ _).mp present).1
  have separate := no_odd_iff live (DeletionParityGraph.Live es w)
    (fun a b link => (edge_matches es w a b).mpr link)
    (fun a h link => (edge_matches es w a h.1).mp ⟨h.2,link⟩)
  exact (hit_iff .odd es w).trans ((not_congr (rooted_odd live clean)).trans
    (separate.trans ((bipartite_iff _ (DeletionParityGraph.live_symm es w)).trans (DeletionParityGraph.live_color es w))))

def witnesses {n : Nat} (es : Edges n) (distinct : ∀ a : Fin n,(a,a)∉es) (k : Nat)
    (mode : DeletionReachBudget.Mode) (narrow : Bool) {groups : DeletionCyclePrune.Rows n}
    (ready : DeletionCycleCNF.cycleRows .odd es=some groups) :
    WitnessEquiv (DeletionParityReach.Source es k)
      (Solutions satProblem (DeletionCycleAttach.build groups k mode narrow)) :=
  (withBudget k (fun w => (odd es distinct w).symm)).trans
    (DeletionCycleAttach.witnesses .odd es k mode narrow ready)

def transport {n : Nat} (es : Edges n) (distinct : ∀ a : Fin n,(a,a)∉es)
    (k : Nat) (mode : DeletionReachBudget.Mode) (narrow : Bool) {groups : DeletionCyclePrune.Rows n}
    (ready : DeletionCycleCNF.cycleRows .odd es=some groups) :
    WitnessEquiv (Solutions satProblem (DeletionParityReach.output es k mode narrow))
      (Solutions satProblem (DeletionCycleAttach.build groups k mode narrow)) :=
  (DeletionParityReach.witnesses es k mode narrow).symm.trans (witnesses es distinct k mode narrow ready)

end NPFormal.DeletionParityCycleBridge
