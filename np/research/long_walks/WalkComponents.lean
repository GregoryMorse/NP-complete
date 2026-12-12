import WalkRejection
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkComponents

abbrev Adj (n : Nat) := Fin n → Fin n → Bool

inductive Connected {n : Nat} (adj : Adj n) : Fin n → Fin n → Prop where
  | self (a : Fin n) : Connected adj a a
  | edge {a b : Fin n} : adj a b=true → Connected adj a b
  | join {a b c : Fin n} : Connected adj a b → Connected adj b c → Connected adj a c

theorem reverse {n : Nat} {adj : Adj n} (symmetric : ∀ a b,adj a b=adj b a)
    {a b : Fin n} (path : Connected adj a b) : Connected adj b a := by
  induction path with
  | self a => exact .self a
  | @edge a b arc => exact .edge ((symmetric b a).trans arc)
  | join _ _ first last => exact .join last first

structure State (n : Nat) where
  group : Fin n → Option (Fin n)
  parent : Fin n → Fin n
  rank : Fin n → Nat
  active : Option (Fin n)
  clock : Nat

structure Invariant {n : Nat} (adj : Adj n) (s : State n) : Prop where
  root : ∀ v r,s.group v=some r → s.group r=some r
  reach : ∀ v r,s.group v=some r → Connected adj r v
  tree : ∀ v r,s.group v=some r →
    (v=r ∧ s.parent v=v) ∨
      (v≠r ∧ s.group (s.parent v)=some r ∧ adj (s.parent v) v=true ∧ s.rank (s.parent v)<s.rank v)
  rank : ∀ v,s.rank v≤s.clock
  boundary : ∀ u r v,s.group u=some r → adj u v=true →
    s.group v=some r ∨ (s.group v=none ∧ s.active=some r)

def initial (n : Nat) : State n := ⟨fun _ => none,id,fun _ => 0,none,0⟩

theorem initial_ok {n : Nat} (adj : Adj n) : Invariant adj (initial n) := by
  constructor
  · intro _ _ impossible; cases impossible
  · intro _ _ impossible; cases impossible
  · intro _ _ impossible; cases impossible
  · intro _; exact Nat.le_refl _
  · intro _ _ _ impossible; cases impossible

def paint {n : Nat} (s : State n) (v p r : Fin n) : State n :=
  ⟨fun u => if u=v then some r else s.group u,
   fun u => if u=v then p else s.parent u,
   fun u => if u=v then s.clock+1 else s.rank u,
   some r,s.clock+1⟩

theorem paint_group {n : Nat} (s : State n) (v p r u : Fin n) (diff : u≠v) :
    (paint s v p r).group u=s.group u := by simp [paint,diff]

theorem paint_parent {n : Nat} (s : State n) (v p r u : Fin n) (diff : u≠v) :
    (paint s v p r).parent u=s.parent u := by simp [paint,diff]

theorem paint_rank {n : Nat} (s : State n) (v p r u : Fin n) (diff : u≠v) :
    (paint s v p r).rank u=s.rank u := by simp [paint,diff]

theorem paint_at {n : Nat} (s : State n) (v p r : Fin n) : (paint s v p r).group v=some r := by
  simp [paint]

theorem paint_preserves {n : Nat} (s : State n) (v p r u x : Fin n)
    (fresh : s.group v=none) (seen : s.group u=some x) :
    (paint s v p r).group u=some x := by
  by_cases eq : u=v
  · rw [eq,fresh] at seen
    cases seen
  · exact (paint_group s v p r u eq).trans seen

theorem parent_not_fresh {n : Nat} (s : State n) (v u r : Fin n)
    (fresh : s.group v=none) (seen : s.group u=some r) : u≠v := by
  rintro rfl
  rw [fresh] at seen
  cases seen

theorem paint_ok {n : Nat} {adj : Adj n} (s : State n) (ok : Invariant adj s)
    (symmetric : ∀ a b,adj a b=adj b a) (v p r : Fin n) (fresh : s.group v=none)
    (joins : (p=v ∧ r=v) ∨ (s.group p=some r ∧ adj p v=true))
    (frontier : ∀ u k w,s.group u=some k → adj u w=true → s.group w=none → k=r) :
    Invariant adj (paint s v p r) := by
  have root' : (paint s v p r).group r=some r := by
    rcases joins with ⟨_,same⟩ | ⟨seen,_⟩
    · subst r
      exact paint_at s v p v
    · exact paint_preserves s v p r r r fresh (ok.root p r seen)
  have reach' : Connected adj r v := by
    rcases joins with ⟨_,rfl⟩ | ⟨seen,arc⟩
    · exact .self _
    · exact .join (ok.reach p r seen) (.edge arc)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u k seen
    by_cases atV : u=v
    · subst u
      rw [paint_at] at seen
      cases seen
      exact root'
    · rw [paint_group _ _ _ _ _ atV] at seen
      exact paint_preserves s v p r k k fresh (ok.root u k seen)
  · intro u k seen
    by_cases atV : u=v
    · subst u
      rw [paint_at] at seen
      cases seen
      exact reach'
    · rw [paint_group _ _ _ _ _ atV] at seen
      exact ok.reach u k seen
  · intro u k seen
    by_cases atV : u=v
    · subst u
      rw [paint_at] at seen
      cases seen
      rcases joins with ⟨rfl,rfl⟩ | ⟨owner,arc⟩
      · exact Or.inl ⟨rfl,by simp [paint]⟩
      · have diffParent := parent_not_fresh s v p r fresh owner
        have diffRoot := parent_not_fresh s v r r fresh (ok.root p r owner)
        refine Or.inr ⟨Ne.symm diffRoot,?_,?_,?_⟩
        · simpa [paint] using paint_preserves s v p r p r fresh owner
        · simpa [paint] using arc
        · simpa [paint,diffParent] using Nat.lt_succ_of_le (ok.rank p)
    · rw [paint_group _ _ _ _ _ atV] at seen
      rcases ok.tree u k seen with ⟨root,par⟩ | ⟨nonroot,par,arc,decreasing⟩
      · exact Or.inl ⟨root,(paint_parent _ _ _ _ _ atV).trans par⟩
      · have diffParent := parent_not_fresh s v (s.parent u) k fresh par
        rw [paint_parent _ _ _ _ _ atV,paint_rank _ _ _ _ _ atV,paint_rank _ _ _ _ _ diffParent]
        exact Or.inr ⟨nonroot,paint_preserves s v p r (s.parent u) k fresh par,arc,decreasing⟩
  · intro u
    by_cases atV : u=v
    · simp [paint,atV]
    · simpa [paint,atV] using Nat.le_succ_of_le (ok.rank u)
  · intro u k w seen edge
    by_cases atV : u=v
    · subst u
      rw [paint_at] at seen
      cases seen
      by_cases endV : w=v
      · subst w; exact Or.inl (paint_at s v p r)
      · rw [paint_group _ _ _ _ _ endV]
        cases h : s.group w with
        | none => exact Or.inr ⟨rfl,rfl⟩
        | some z =>
          have back := (symmetric w v).trans edge
          have same := frontier w z v h back fresh
          cases same
          exact Or.inl rfl
    · rw [paint_group _ _ _ _ _ atV] at seen
      rcases ok.boundary u k w seen edge with old | ⟨none,_⟩
      · exact Or.inl (paint_preserves s v p r w k fresh old)
      · have eq := frontier u k w seen edge none
        subst k
        by_cases endV : w=v
        · subst w; exact Or.inl (paint_at s v p r)
        · exact Or.inr ⟨(paint_group _ _ _ _ _ endV).trans none,rfl⟩

def pairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun a => (List.finRange n).map fun b => (a,b))

theorem listed {n : Nat} (a b : Fin n) : (a,b)∈pairs n := by
  exact List.mem_flatMap.mpr ⟨a,List.mem_finRange a,List.mem_map.mpr ⟨b,List.mem_finRange b,rfl⟩⟩

def canGrow {n : Nat} (adj : Adj n) (s : State n) (e : Fin n × Fin n) : Bool :=
  (s.group e.1).isSome && (s.group e.1 == s.active) && (s.group e.2 == none) && adj e.1 e.2

theorem can_grow_iff {n : Nat} (adj : Adj n) (s : State n) (a b : Fin n) :
    canGrow adj s (a,b)=true ↔ ∃ r,s.group a=some r ∧ s.active=some r ∧ s.group b=none ∧ adj a b=true := by
  cases group : s.group a with
  | none => simp [canGrow,group]
  | some r =>
    simp only [canGrow,group,Option.isSome_some,Bool.true_and,Bool.and_eq_true,beq_iff_eq,
      Option.some.injEq,exists_eq_left']
    constructor
    · rintro ⟨⟨owner,fresh⟩,arc⟩
      exact ⟨owner.symm,fresh,arc⟩
    · rintro ⟨owner,fresh,arc⟩
      exact ⟨⟨owner.symm,fresh⟩,arc⟩

def candidate {n : Nat} (adj : Adj n) (s : State n) : Option (Fin n × Fin n) := (pairs n).find? (canGrow adj s)

def unseen {n : Nat} (s : State n) : List (Fin n) := (List.finRange n).filter (fun a => s.group a == none)

theorem mem_unseen {n : Nat} (s : State n) (a : Fin n) : a∈unseen s ↔ s.group a=none := by simp [unseen]

def step {n : Nat} (adj : Adj n) (s : State n) : State n :=
  match candidate adj s,s.active with
  | some (a,b),some r => paint s b a r
  | _,_ => match (unseen s).head? with
    | none => s
    | some v => paint s v v v

theorem no_fringe {n : Nat} {adj : Adj n} (s : State n) (ok : Invariant adj s)
    (none : candidate adj s=Option.none) (a r b : Fin n) (inGroup : s.group a=some r)
    (edge : adj a b=true) (fresh : s.group b=Option.none) : False := by
  rcases ok.boundary a r b inGroup edge with hit | ⟨_,active⟩
  · rw [fresh] at hit
    cases hit
  · have off := List.find?_eq_none.mp none (a,b) (listed a b)
    exact off ((can_grow_iff adj s a b).mpr ⟨r,inGroup,active,fresh,edge⟩)

theorem source_found {n : Nat} {adj : Adj n} (s : State n) (a b : Fin n)
    (h : candidate adj s=some (a,b)) : ∃ r,s.group a=some r ∧ s.active=some r ∧ s.group b=none ∧ adj a b=true :=
  (can_grow_iff adj s a b).mp (List.find?_some h)

theorem step_ok {n : Nat} {adj : Adj n} (s : State n) (ok : Invariant adj s)
    (symmetric : ∀ a b,adj a b=adj b a) : Invariant adj (step adj s) := by
  cases scan : candidate adj s with
  | none =>
    cases available : (unseen s).head? with
    | none => simpa [step,scan,available] using ok
    | some v =>
      have fresh := (mem_unseen s v).mp (List.mem_of_head? available)
      have next := paint_ok s ok symmetric v v v fresh (Or.inl ⟨rfl,rfl⟩)
        (fun a r b owner arc pending => (no_fringe s ok scan a r b owner arc pending).elim)
      simpa [step,scan,available] using next
  | some e =>
    obtain ⟨a,b⟩ := e
    obtain ⟨r,old,active,fresh,arc⟩ := source_found s a b scan
    have next := paint_ok s ok symmetric b a r fresh (Or.inr ⟨old,arc⟩) (by
      intro u k v owner edge pending
      rcases ok.boundary u k v owner edge with joined | ⟨_,was⟩
      · rw [pending] at joined
        cases joined
      · exact Option.some.inj (was.symm.trans active))
    simpa [step,scan,active] using next

theorem unseen_decreases {n : Nat} (s : State n) (v p r : Fin n) (fresh : s.group v=none) :
    (unseen (paint s v p r)).length<(unseen s).length := by
  have absent : v∉unseen (paint s v p r) := by
    intro appears
    have wrong := (mem_unseen _ v).mp appears
    rw [paint_at] at wrong
    cases wrong
  have simple := (List.nodup_finRange n).filter (fun i => (paint s v p r).group i==none)
  have extra := (List.nodup_cons.mpr ⟨absent,simple⟩).length_le_of_subset (l₂:=unseen s) (by
    intro u seen
    rcases List.mem_cons.mp seen with same | later
    · subst u
      exact (mem_unseen s v).mpr fresh
    · have diff : u≠v := fun eq => absent (eq ▸ later)
      have notDrawn := (mem_unseen _ u).mp later
      rw [paint_group _ _ _ _ _ diff] at notDrawn
      exact (mem_unseen s u).mpr notDrawn)
  exact extra

theorem step_decreases {n : Nat} (adj : Adj n) (s : State n) (todo : unseen s≠[]) :
    (unseen (step adj s)).length<(unseen s).length := by
  cases scan : candidate adj s with
  | none =>
    cases available : (unseen s).head? with
    | none => exact False.elim (todo (List.head?_eq_none_iff.mp available))
    | some v =>
      have fresh := (mem_unseen s v).mp (List.mem_of_head? available)
      simpa [step,scan,available] using unseen_decreases s v v v fresh
  | some e =>
    obtain ⟨a,b⟩ := e
    obtain ⟨r,_,active,fresh,_⟩ := source_found s a b scan
    simpa [step,scan,active] using unseen_decreases s b a r fresh

theorem step_done {n : Nat} (adj : Adj n) (s : State n) (done : unseen s=[]) : step adj s=s := by
  cases scan : candidate adj s with
  | none => simp [step,scan,done]
  | some e =>
    obtain ⟨a,b⟩ := e
    have fresh := (source_found s a b scan).elim (fun _ facts => facts.2.2.1)
    have seen := (mem_unseen s b).mpr fresh
    rw [done] at seen
    cases seen

def run {n : Nat} (adj : Adj n) : Nat → State n → State n
  | 0,s => s
  | k+1,s => run adj k (step adj s)

theorem run_ok {n : Nat} {adj : Adj n} (symmetric : ∀ a b,adj a b=adj b a) (k : Nat)
    (s : State n) (ok : Invariant adj s) : Invariant adj (run adj k s) := by
  induction k generalizing s with
  | zero => exact ok
  | succ k ih => exact ih _ (step_ok s ok symmetric)

theorem exhaust {n : Nat} (adj : Adj n) (s : State n) (k : Nat) (enough : (unseen s).length≤k) :
    unseen (run adj k s)=[] := by
  induction k generalizing s with
  | zero => exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
  | succ k ih =>
    change unseen (run adj k (step adj s))=[]
    apply ih
    by_cases done : unseen s=[]
    · simp [step_done adj s done,done]
    · exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (step_decreases adj s done) enough)

def compute {n : Nat} (adj : Adj n) : State n := run adj n (initial n)

theorem computed_ok {n : Nat} (adj : Adj n) (symmetric : ∀ a b,adj a b=adj b a) : Invariant adj (compute adj) :=
  run_ok symmetric n (initial n) (initial_ok adj)

theorem computed_done {n : Nat} (adj : Adj n) : unseen (compute adj)=[] := by
  apply exhaust
  have size := List.length_filter_le (fun a : Fin n => (initial n).group a == none) (List.finRange n)
  simpa only [unseen,List.length_finRange] using size

def labels {n : Nat} (adj : Adj n) (a : Fin n) : Fin n := ((compute adj).group a).getD a

theorem labels_some {n : Nat} (adj : Adj n) (a : Fin n) : (compute adj).group a=some (labels adj a) := by
  cases h : (compute adj).group a with
  | none =>
    have seen := (mem_unseen (compute adj) a).mpr h
    rw [computed_done] at seen
    cases seen
  | some r => simp [labels,h]

theorem labels_root {n : Nat} (adj : Adj n) (symmetric : ∀ a b,adj a b=adj b a) (a : Fin n) :
    labels adj (labels adj a)=labels adj a :=
  Option.some.inj ((labels_some adj (labels adj a)).symm.trans
    ((computed_ok adj symmetric).root a (labels adj a) (labels_some adj a)))

theorem labels_edge {n : Nat} (adj : Adj n) (symmetric : ∀ a b,adj a b=adj b a)
    (a b : Fin n) (arc : adj a b=true) : labels adj a=labels adj b := by
  rcases (computed_ok adj symmetric).boundary a (labels adj a) b (labels_some adj a) arc with joined | ⟨none,_⟩
  · exact Option.some.inj (joined.symm.trans (labels_some adj b))
  · rw [labels_some] at none
    cases none

theorem labels_connected {n : Nat} (adj : Adj n) (symmetric : ∀ a b,adj a b=adj b a) (a b : Fin n) :
    labels adj a=labels adj b ↔ Connected adj a b := by
  constructor
  · intro same
    have first := (computed_ok adj symmetric).reach a (labels adj a) (labels_some adj a)
    have last := (computed_ok adj symmetric).reach b (labels adj b) (labels_some adj b)
    rw [same] at first
    exact .join (reverse symmetric first) last
  · intro moves
    induction moves with
    | self _ => rfl
    | edge e => exact labels_edge adj symmetric _ _ e
    | join _ _ x y => exact x.trans y

theorem chosen_parent {n : Nat} (adj : Adj n) (symm : ∀ a b,adj a b=adj b a) (v : Fin n) :
    let s := compute adj
    (v=labels adj v ∧ s.parent v=v) ∨
      (v≠labels adj v ∧ labels adj (s.parent v)=labels adj v ∧ adj (s.parent v) v=true ∧ s.rank (s.parent v)<s.rank v) := by
  rcases (computed_ok adj symm).tree v (labels adj v) (labels_some adj v) with done | ⟨other,owner,arc,rank⟩
  · exact Or.inl done
  · exact Or.inr ⟨other,Option.some.inj ((labels_some adj _).symm.trans owner),arc,rank⟩

end NPFormal.WalkComponents
