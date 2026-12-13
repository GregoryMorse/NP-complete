import ChoiceGraph
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal

open OrCubeBounds LocalTupleClauses

abbrev Index (p : CNF) := Fin (clauses p).length
abbrev row (p : CNF) (j : Index p) := (clauses p).get j
abbrev width (p : CNF) (j : Index p) := (row p j).length
abbrev Pick (p : CNF) := (j : Index p) → Fin (width p j)

def coord (p : CNF) (j : Index p) (w : Fin p.n → Bool) (k : Fin (width p j)) :=
  ((row p j).get k).eval w

theorem sat_iff (p : CNF) (w : Fin p.n → Bool) :
    p.Satisfied w ↔ ∀ j,∃ k,coord p j w k=true := by
  apply ((PalomarBridge.satisfied_iff_all (LocalTupleClauses.output p) w).symm.trans (satisfied p w)).symm.trans
  change ((clauses p).all fun r => r.any fun l => l.eval w)=true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro h j
    obtain ⟨l,mem,hit⟩ := List.any_eq_true.mp (h _ (List.get_mem (clauses p) j))
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨k,hit⟩
  · intro h r hr
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
    obtain ⟨k,hit⟩ := h j
    exact List.any_eq_true.mpr ⟨_,List.get_mem _ k,hit⟩

def cube {d : Nat} (unique : Bool) (a : Fin d) : Cube d :=
  if unique then firstTrueCube a else literal a

/-- A conflict with an input value occurs exactly when a pin on that
    coordinate requires the other literal value. Tag bits never occur. -/
def accepts {n b : Nat} (r : List (Literal n)) (c : Cube r.length)
    (x : Fin (n+b) × Bool) : Bool :=
  (List.finRange r.length).all fun k =>
    let l := r.get k
    x.1 != l.index.castAdd b || c k == none || c k == some (l.eval (fun _ => x.2))

def project {n b : Nat} (w : Fin (n+b) → Bool) : Fin n → Bool := fun i => w (i.castAdd b)

theorem accepts_iff {n b : Nat} (r : List (Literal n)) (c : Cube r.length)
    (w : Fin (n+b) → Bool) :
    (∀ i,accepts (b:=b) r c (i,w i)=true) ↔
      holds c (fun k => (r.get k).eval (project w))=true := by
  simp only [accepts,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq,holds_iff,Literal.eval,project]
  constructor
  · intro h k
    simpa using h ((r.get k).index.castAdd b) k
  · intro h i k
    by_cases same : i=(r.get k).index.castAdd b
    · subst i
      simpa using h k
    · exact Or.inl (Or.inl same)

def layout (p : CNF) (unique : Bool) (b : Nat) : Plan where
  n := p.n+b
  m := (clauses p).length
  d := width p
  fits x y := accepts (b:=b) (row p y.1) (cube unique y.2) x

theorem legal_iff (p : CNF) (unique : Bool) (b : Nat)
    (w : Fin (p.n+b) → Bool) (a : Pick p) :
    (layout p unique b).legal (w,a) ↔
      ∀ j,holds (cube unique (a j)) (coord p j (project w))=true := by
  constructor
  · exact fun h j => (accepts_iff (row p j) _ w).mp (fun i => h i j)
  · exact fun h i j => (accepts_iff (row p j) _ w).mpr (h j) i

abbrev Legal (p : CNF) (unique : Bool) (b : Nat) :=
  {x // (layout p unique b).legal x}

def first (p : CNF) (s : Solutions satProblem p) (j : Index p) :=
  (FirstTrueStar.exactWitnesses (coord p j s.val) ((sat_iff p s.val).mp s.property j)).encode ()

def extend (p : CNF) (unique : Bool) (b : Nat) (s : Solutions satProblem p)
    (tag : Fin b → Bool) : Legal p unique b :=
  ⟨(Fin.addCases (motive:=fun _ => Bool) s.val tag,fun j => (first p s j).val),by
    apply (legal_iff p unique b _ _).mpr
    have same : project (n:=p.n) (b:=b) (Fin.addCases (motive:=fun _ => Bool) s.val tag)=s.val := by
      funext i
      exact Fin.addCases_left (motive:=fun _ => Bool) (left:=s.val) (right:=tag) i
    rw [same]
    intro j
    cases unique with
    | true => exact (prefix_iff _ _).mpr (first p s j).property
    | false => exact (literal_iff _ _).mpr (((FirstTrueStar.first_iff _ _).mp (first p s j).property).1)⟩

def recover (p : CNF) (unique : Bool) (b : Nat) (x : Legal p unique b) :
    Solutions satProblem p :=
  ⟨project (b:=b) x.val.1,by
    apply (sat_iff p _).mpr
    intro j
    have hit := (legal_iff p unique b _ _).mp x.property j
    refine ⟨x.val.2 j,?_⟩
    cases unique with
    | true => exact ((FirstTrueStar.first_iff _ _).mp ((prefix_iff _ _).mp hit)).1
    | false => exact (literal_iff _ _).mp hit⟩

def uniquePicks (p : CNF) (b : Nat) :
    WitnessEquiv (Solutions satProblem p × (Fin b → Bool)) (Legal p true b) where
  encode x := extend p true b x.1 x.2
  decode y := (recover p true b y,fun i => y.val.1 (i.natAdd p.n))
  decode_encode x := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact Fin.addCases_left (motive:=fun _ => Bool) (left:=x.1.val) (right:=x.2) i
    · funext i
      exact Fin.addCases_right (motive:=fun _ => Bool) (left:=x.1.val) (right:=x.2) i
  encode_decode y := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      cases i using Fin.addCases <;> simp [extend,recover,project]
    · funext j
      have ok := (prefix_iff _ _).mp ((legal_iff p true b _ _).mp y.property j)
      exact congrArg Subtype.val
        (FirstTrueStar.exact_unique (first p (recover p true b y) j) ⟨y.val.2 j,ok⟩)

abbrev IS := SubsetDuality.problem .independent

def output (p : CNF) (unique : Bool) (b : Nat) : SubsetDuality.Instance :=
  if ([] : List (Literal p.n))∈clauses p then SatIndependentSet.dead else (layout p unique b).output

def live (p : CNF) (unique : Bool) (b : Nat) :
    WitnessEquiv (Legal p unique b) (Solutions IS (output p unique b)) := by
  unfold output
  split
  · next h =>
    let bad := fun x => SatIndependentSet.impossible p h (recover p unique b x)
    exact ⟨fun x => (bad x).elim,fun y => (SatIndependentSet.deadImpossible y).elim,
      fun x => (bad x).elim,fun y => (SatIndependentSet.deadImpossible y).elim⟩
  · exact (layout p unique b).witnesses

def forward (p : CNF) (s : Solutions satProblem p) : Solutions IS (output p false 0) :=
  (live p false 0).encode (extend p false 0 s Fin.elim0)

def back (p : CNF) (y : Solutions IS (output p false 0)) : Solutions satProblem p :=
  recover p false 0 ((live p false 0).decode y)

def decision : DecisionReduction satProblem IS where
  map p := output p false 0
  correct p := ⟨fun ⟨s⟩ => ⟨forward p s⟩,fun ⟨y⟩ => ⟨back p y⟩⟩

def plain : ParsimoniousReduction satProblem IS where
  map p := output p true 0
  witnesses p :=
    let unit : WitnessEquiv (Solutions satProblem p) (Solutions satProblem p × (Fin 0 → Bool)) :=
      ⟨fun s => (s,Fin.elim0),Prod.fst,fun _ => rfl,by
        intro s; exact Prod.ext rfl (funext fun i => Fin.elim0 i)⟩
    (unit.trans (uniquePicks p 0)).trans (live p true 0)

def tag : WitnessEquiv (Fin 1 → Bool) (Fin 2) where
  encode t := WitnessEquiv.boolFin.encode (t 0)
  decode i _ := WitnessEquiv.boolFin.decode i
  decode_encode t := by
    funext j
    have eq : j=0 := by omega
    rw [eq,WitnessEquiv.boolFin.decode_encode]
  encode_decode i := WitnessEquiv.boolFin.encode_decode i

def twice : UniformReduction satProblem IS where
  map p := output p true 1
  factor _ := 2
  positive _ := by decide
  witnesses p := ((live p true 1).symm.trans (uniquePicks p 1).symm).trans
    ((WitnessEquiv.refl _).product tag)

end SubsetChoices
