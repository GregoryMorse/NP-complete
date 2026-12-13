import TerminalRename
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace TernaryColor

def ordered (a b : Nat) := (min a b,max a b)

def project (vs : List Nat) (b : Row) (e : Nat × Nat) :=
  ordered (name vs b e.1) (name vs b e.2)

def unique : Graph → Graph
  | [] => []
  | e::es => if e ∈ es then unique es else e::unique es

theorem mem_unique {e : Nat × Nat} {es : Graph} : e ∈ unique es ↔ e ∈ es := by
  induction es with
  | nil => simp [unique]
  | cons a xs ih =>
    rw [unique]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem simple_unique (es : Graph) : (unique es).Nodup ∧ (unique es).length ≤ es.length := by
  induction es with
  | nil => exact ⟨List.nodup_nil,Nat.le_refl _⟩
  | cons a xs ih =>
    rw [unique,List.length_cons]
    split
    · exact ⟨ih.1,by omega⟩
    · rw [List.nodup_cons,List.length_cons]
      exact ⟨⟨by rwa [mem_unique],ih.1⟩,by omega⟩

def internal (e : Nat × Nat) : Bool := decide (6 ≤ e.1 ∨ 6 ≤ e.2)

def clean (vs : List Nat) (es : Graph) (b : Row) :=
  unique ((es.filter internal).map (project vs b))

def Simple (n : Nat) (es : Graph) := es.Nodup ∧ ∀ e ∈ es, e.1 < e.2 ∧ 6 ≤ e.2 ∧ e.2 < 6+n

theorem slot_mem {n i : Nat} :
    i ∈ slots n ↔ 6 ≤ i ∧ i < 6+n := by
  simp only [slots,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,h,rfl⟩; omega
  · intro h; exact ⟨i-6,by omega,by omega⟩

theorem Simple.fits {n : Nat} {es : Graph} (s : Simple n es) : Fits (slots n) es := by
  refine ⟨List.nodup_range' 1,fun _ m => (slot_mem.mp m).1,?_⟩
  intro e m
  have z := s.2 e m
  rw [slot_mem,slot_mem]
  omega

variable {vs : List Nat} {es : Graph} {bad : Row}

theorem size_clean (vs : List Nat) (es : Graph) (b : Row) :
    (clean vs es b).length ≤ es.length := by
  apply Nat.le_trans (simple_unique _).2
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem simple_clean (h : Fits vs es) (b : Row) : Simple vs.length (clean vs es b) := by
  refine ⟨(simple_unique _).1,?_⟩
  intro e he
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp (mem_unique.mp he)
  obtain ⟨u,v⟩ := List.mem_filter.mp m
  simp only [internal,decide_eq_true_eq] at v
  obtain ⟨ne,left,right⟩ := h.2.2 _ u
  have dim (i : Nat) (l : live vs i) :
      name vs b i < 6 + vs.length ∧ (6 ≤ i → 6 ≤ name vs b i) := by
    by_cases small : i < 6
    · rw [name,ite_eq_left small]
      have := (move_laws b i small).1
      omega
    rw [name,ite_eq_right small]
    have := List.idxOf_lt_length_iff.mpr (l.resolve_left small)
    omega
  have := dim _ left
  have := dim _ right
  have sep := mt (injection b left right).mp ne
  simp only [project,ordered]
  omega

theorem listed (r : Row) : r ∈ rows := by
  rcases r with ⟨x,y,z⟩; revert x y z; decide

theorem supplied_test : ∀ i j : Fin 6, ∀ x y z : Bool,
    base (x,y,z) i.val = base (x,y,z) j.val →
    rows.any (fun r => r != (x,y,z) && base r i.val == base r j.val) = true := by
  decide +kernel

theorem supplied (h : Fits vs es) (ok : Decision vs es bad) (e : Nat × Nat)
    (m : e ∈ es) (no : internal e ≠ true) (r : Row) (f : Word) (mem : f ∈ extend vs (base r)) :
    f e.1 ≠ f e.2 := by
  simp [internal] at no
  have a : e.1 < 6 := by omega
  have b : e.2 < 6 := by omega
  have ua : e.1 ∉ vs := fun inV => (Nat.not_le.mpr a) (h.2.1 _ inV)
  have ub : e.2 ∉ vs := fun inV => (Nat.not_le.mpr b) (h.2.1 _ inV)
  rw [movable.mp mem _ ua,movable.mp mem _ ub]
  intro eq
  have again : ∃ t, t ≠ bad ∧ base t e.1 = base t e.2 := by
    by_cases different : r ≠ bad
    · exact ⟨r,different,eq⟩
    have rr := Classical.byContradiction different
    subst bad
    rcases r with ⟨x,y,z⟩
    obtain ⟨t,_,p⟩ := List.any_eq_true.mp (supplied_test ⟨_,a⟩ ⟨_,b⟩ x y z eq)
    exact ⟨t,by simpa using p⟩
  obtain ⟨t,different,same⟩ := again
  obtain ⟨g,fixed,valid⟩ := (exists_color _ _ _).mp ((ok t).mpr different)
  exact valid _ m (by rw [fixed _ ua,fixed _ ub,same])

theorem strip (h : Fits vs es) (ok : Decision vs es bad) (r : Row) :
    count vs es r = count vs (es.filter internal) r := by
  apply List.countP_congr
  intro f mf
  rw [legal_iff,legal_iff]
  constructor
  · exact fun works e m => works e (List.mem_filter.mp m).1
  · intro works e m
    by_cases yes : internal e = true
    · exact works e (List.mem_filter.mpr ⟨m,yes⟩)
    exact supplied h ok e m yes r f mf

theorem project_law (h : Fits vs es) (b : Row) (f g : Word) (rel : Related vs b vs f g) :
    legal (es.filter internal) f = true ↔ legal (clean vs es b) g = true := by
  have law (e : Nat × Nat) (m : e ∈ es.filter internal) :
      g (project vs b e).1 ≠ g (project vs b e).2 ↔ f e.1 ≠ f e.2 := by
    have side := (h.2.2 _ (List.mem_filter.mp m).1).2
    have p : paint b (f e.1) ≠ paint b (f e.2) ↔ f e.1 ≠ f e.2 := by
      cases eq : flipColors b
      · simp [paint,eq]
      · simp only [paint,eq,ite_true]
        exact (by decide : ∀ x y, invert x ≠ invert y ↔ x ≠ y) _ _
    by_cases le : name vs b e.1 ≤ name vs b e.2
    · simpa only [ordered,project,Nat.min_eq_left le,Nat.max_eq_right le,
        rel _ side.1,rel _ side.2] using p
    have ge := Nat.le_of_not_ge le
    simp only [ordered,project,Nat.min_eq_right ge,Nat.max_eq_left ge,rel _ side.1,rel _ side.2]
    exact ne_comm.trans p
  rw [legal_iff,legal_iff]
  constructor
  · intro good a m
    obtain ⟨e,k,rfl⟩ := List.mem_map.mp (mem_unique.mp m)
    exact (law _ k).mpr (good e k)
  · intro good e m
    exact (law _ m).mp (good _ (mem_unique.mpr (List.mem_map.mpr ⟨e,m,rfl⟩)))

theorem recode (h : Fits vs es) (ok : Decision vs es bad) (r : Row) :
    count vs es r = count (slots vs.length) (clean vs es bad) (orient bad r) := by
  rw [strip h ok]
  unfold count
  rw [← names h bad]
  exact switch_count bad vs (fun _ x => x) r _ _ (project_law h bad)

variable {n d : Nat}

theorem Decision.canonical (ok : Decision vs es bad) (fit : Fits vs es) (len : vs.length=n) :
    Decision (slots n) (clean vs es bad) (orient bad bad) := by
  subst n
  intro r
  have inv : orient bad r ≠ bad ↔ r ≠ orient bad bad := by
    constructor
    · intro a h; subst r; exact a (back _ _)
    · intro a h; apply a; exact (back bad r).symm.trans (congrArg (orient bad) h)
  have same := recode fit ok (orient bad r)
  rw [back] at same
  rw [←same,ok,inv]

theorem Uniform.canonical (u : Uniform vs es bad d) (fit : Fits vs es) (len : vs.length=n) :
    Uniform (slots n) (clean vs es bad) (orient bad bad) d := by
  subst n
  refine ⟨u.1,fun r => ?_⟩
  have same := recode fit u.decision (orient bad r)
  rw [back] at same
  rw [←same,u.2]
  have inv : orient bad r = bad ↔ r = orient bad bad := by
    constructor
    · intro h; exact (back bad r).symm.trans (congrArg (orient bad) h)
    · rintro rfl; exact back _ _
  simp [inv]

end TernaryColor
