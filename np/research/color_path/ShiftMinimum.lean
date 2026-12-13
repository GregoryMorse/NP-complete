import ShiftSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace ColorPath
open NPFormal
open PaletteOR (Color bit)

open PaletteSizes (gates)
open Cell (Implements Valid value)

structure Block where
  helpers : Nat
  edges : List (Cell.Edge (Fin helpers))
  ok : Implements edges

def Split (b : Block) : Prop :=
  ∃ (s x : Bool) (f g : Fin b.helpers → Color), f≠g ∧
    Valid b.edges (value (state s) (bit x) (state (s || x)) f) ∧
    Valid b.edges (value (state s) (bit x) (state (s || x)) g)

theorem splitNeedsTwo (b : Block) (h : Split b) : 2 ≤ b.helpers := by
  obtain ⟨s,x,f,g,ne,hf,hg⟩ := h
  have large : ¬b.helpers≤1 := fun small => ne
    ((Cell.unique _ b.ok small s x f hf).trans (Cell.unique _ b.ok small s x g hg).symm)
  omega

def aux (bs : List Block) := (bs.map Block.helpers).sum
def wires (bs : List Block) := (bs.map (fun b => b.edges.length)).sum

theorem private_cost (bs : List Block) :
    bs.length≤aux bs ∧ 5*bs.length≤wires bs ∧
    ((∃ b∈bs, Split b) → bs.length+1≤aux bs) := by
  induction bs with
  | nil => simp [aux,wires]
  | cons a rest ih =>
    have hv := Cell.needsHelper _ a.ok
    have he := Cell.minimum _ a.ok
    have vertices : aux (a::rest)=a.helpers+aux rest := rfl
    have links : wires (a::rest)=a.edges.length+wires rest := rfl
    rw [vertices,links,List.length_cons]
    refine ⟨by omega,by omega,?_⟩
    rintro ⟨b,h,s⟩
    rcases List.mem_cons.mp h with same|tail
    · subst b; have := splitNeedsTwo a s; omega
    · have := ih.2.2 ⟨b,tail,s⟩; omega

/-- Each position is an independently reusable update. The first call
    receives the fixed initial state. The terminal comparison is fixed.
    Count edge requests before coalescing equal endpoints. -/
structure Alternative (p : CNF) where
  orientation : Fin p.n → Bool
  steps : List Block
  length : steps.length=gates p.clauses
  spare : Nat

def railCount {p : CNF} (a : Alternative p) :=
  (PaletteTape.negativeIndices (recode (ports p) a.orientation)).length

def vertices {p : CNF} (a : Alternative p) :=
  p.n+railCount a+a.steps.length+aux a.steps+pinCount p+a.spare

def requests {p : CNF} (a : Alternative p) :=
  p.n+2*railCount a+wires a.steps+p.clauses.length

def Multiple {p : CNF} (a : Alternative p) : Prop :=
  0<a.spare ∨ ∃ b∈a.steps, Split b

/-- If two lifts agree on the inputs, the states are determined. Distinct
    lifts must differ either off the tape or on one local extension. -/
def Local (b : Block) (s x : Bool) :=
  {f : Fin b.helpers → Color // Valid b.edges (value (state s) (bit x) (state (s || x)) f)}

def Extensions {p : CNF} (a : Alternative p) (s x : Fin a.steps.length → Bool) :=
  (Fin a.spare → Color) × ((i : Fin a.steps.length) → Local (a.steps.get i) (s i) (x i))

theorem split_of_two {p : CNF} (a : Alternative p) (s x : Fin a.steps.length → Bool)
    (u v : Extensions a s x) (ne : u≠v) : Multiple a := by
  by_cases pos : 0<a.spare
  · exact Or.inl pos
  apply Classical.byContradiction
  intro small
  apply ne
  apply Prod.ext
  · funext i
    have h := i.isLt
    omega
  · funext i
    apply Subtype.ext
    apply Classical.byContradiction
    intro differ
    exact small (.inr ⟨a.steps.get i,List.get_mem _ _,s i,x i,(u.2 i).val,(v.2 i).val,
      differ,(u.2 i).property,(v.2 i).property⟩)

theorem minimum (p : CNF) (live : []∉p.clauses) (a : Alternative p) :
    (pre.map p).graph.n≤vertices a ∧
    (plan p).edges.length≤requests a ∧
    (Multiple a → (strict.map p).graph.n≤vertices a) := by
  have cost := private_cost a.steps
  have orientation : (mixed (ports p)).length ≤ railCount a := phaseMinimum (ports p) a.orientation
  have fit := a.length
  rw [(orders p live).1,(orders p live).2,(plan_size p live).2]
  unfold order vertices requests
  refine ⟨by omega,by omega,?_⟩
  rintro (spare|split)
  · omega
  · have := cost.2.2 split; omega

def chosen (p : CNF) (tag : Bool) : Alternative p :=
  ⟨phase p,List.replicate (gates p.clauses) ⟨1,Cell.design,Cell.realizes⟩,
    List.length_replicate,if tag then 1 else 0⟩

theorem reaches (p : CNF) (live : []∉p.clauses) :
    (pre.map p).graph.n=vertices (chosen p false) ∧
    (strict.map p).graph.n=vertices (chosen p true) ∧
    Multiple (chosen p true) ∧
    (∀ t, (plan p).edges.length=requests (chosen p t)) := by
  have sizes (m : Nat) :
      let steps : List Block := List.replicate m ⟨1,Cell.design,Cell.realizes⟩
      aux steps=m ∧ wires steps=5*m := by
    induction m with
    | zero => simp [aux,wires]
    | succ k ih =>
      simp only [aux,wires,List.replicate_succ,List.map_cons,List.sum_cons,Cell.attained.2] at ih ⊢
      omega
  have h := sizes (gates p.clauses)
  have rails (tag) : railCount (chosen p tag)=(mixed (ports p)).length :=
    congrArg List.length (attained _)
  rw [(orders p live).1,(orders p live).2]
  refine ⟨?_,?_,.inl (by exact Nat.one_pos),?_⟩
  · rw [vertices,rails]
    simp [order,chosen,h.1]
    omega
  · rw [vertices,rails]
    simp [order,chosen,h.1]
    omega
  · intro t
    rw [(plan_size p live).2,requests,rails]
    exact congrArg (fun z => p.n+2*(mixed (ports p)).length+z+p.clauses.length) h.2.symm

/-- With the labelled triangle retained, the three pin costs are fixed.
    The triangle supplies all six permutations without any spare vertex. -/
theorem triangle_minimum (p : CNF) (live : []∉p.clauses) (a : Alternative p) :
    (raw.map p).n=p.n+(mixed (ports p)).length+2*gates p.clauses+3 ∧
    (normalized.map p).n=(raw.map p).n ∧
    (raw.map p).n≤p.n+railCount a+a.steps.length+aux a.steps+3+a.spare ∧
    3+(plan p).edges.length≤3+requests a ∧ raw.factor p=6 := by
  have dimension : (raw.map p).n=(plan p).dim := by
    change (frame p).dim=_
    rw [frame,ite_eq_right live]
  have orientation : (mixed (ports p)).length ≤ railCount a := phaseMinimum (ports p) a.orientation
  have cost := (private_cost a.steps).1
  have fit := a.length
  have size := (plan_size p live).1
  exact ⟨by omega,rfl,by omega,Nat.add_le_add_left (minimum p live a).2.1 _,rfl⟩

end ColorPath
