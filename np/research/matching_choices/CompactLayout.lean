import Clause
import ExactOneMatchingWitnesses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace MatchingChoices
open NPFormal NPFormal.ExactOneMatching
open NPFormal.MatchingPorts (Axis Perfect)
open NPFormal.PermutationMatrix (ExactlyOne)
open NPFormal.MatchingOccurrenceCycle (next previous)

inductive Mode where | decision | exact | strict
  deriving DecidableEq

abbrev Occ (p : Input) := Fin (occurrenceCount p)
abbrev Cl (p : Input) := Fin (clauseCount p)
abbrev Color := Fin 3

def wide (d : Mode) (i : Nat) : Bool := d == .strict && i == 0

def blocks (p : Input) (d : Mode) : Nat :=
  if d = .decision then 0 else (unused p).length + (wide d (clauseCount p)).toNat

abbrev Block (p : Input) (d : Mode) := Fin (blocks p d)
abbrev Port (p : Input) (d : Mode) := (Occ p × Color) ⊕ (Block p d × Fin 4)
abbrev Node (p : Input) (d : Mode) := Occ p ⊕ (Block p d × Fin 2)
abbrev order (p : Input) (d : Mode) := occurrenceCount p + 2 * blocks p d

def cells (s : Bool) : List (Color × Color) :=
  if s then [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
  else [(0,0),(0,1),(1,0),(1,1),(1,2),(2,0),(2,2)]

theorem cells_spec : ∀ s, (cells s).Nodup ∧ (cells s).length = 7 + 2*s.toNat := by decide

def picks (p : Input) (d : Mode) (c : Cl p) : List (Port p d) :=
  (cells (wide d c.val)).map fun b => .inl (occurrence c b.1,b.2)

def spare (p : Input) (d : Mode) (g : Block p d) : List (Port p d) :=
  (List.finRange 4).map fun i => .inr (g,i)

def tape (p : Input) (d : Mode) : List (Port p d) :=
  (List.finRange (clauseCount p)).flatMap (picks p d) ++
  (List.finRange (blocks p d)).flatMap (spare p d)

theorem picks_mem (p : Input) (d : Mode) (c : Cl p) (i : Occ p) (x : Color) :
    Sum.inl (i,x) ∈ picks p d c ↔ clauseOf i = c ∧
      (positionInClause i,x) ∈ cells (wide d c.val) := by
  constructor
  · intro mem
    obtain ⟨⟨a,b⟩,ok,h⟩ := List.mem_map.mp mem
    change Sum.inl (occurrence c a,b) = (Sum.inl (i,x) : Port p d) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
    simpa using ok
  · rintro ⟨rfl,mem⟩
    exact List.mem_map.mpr ⟨(positionInClause i,x),mem,by simp⟩

@[simp] theorem core_mem (p : Input) (d : Mode) (i : Occ p) (x : Color) :
    Sum.inl (i,x) ∈ tape p d ↔ (positionInClause i,x) ∈ cells (wide d (clauseOf i).val) := by
  simp [tape,picks_mem,spare]

@[simp] theorem free_mem (p : Input) (d : Mode) (g : Block p d) (r : Fin 4) :
    Sum.inr (g,r) ∈ tape p d := by
  simp [tape,spare]

theorem disjoint_rows {A B : Type} (ls : List A) (f : A → List B) (no : ls.Nodup)
    (each : ∀ i, (f i).Nodup) (apart : ∀ i j x, x ∈ f i → x ∈ f j → i=j) :
    (ls.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => each i,no.imp ?_⟩
  intro i j ne x hx y hy eq
  subst y
  exact ne (apart i j x hx hy)

theorem unique (p : Input) (d : Mode) : (tape p d).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨disjoint_rows _ _ (List.nodup_finRange _) ?_ ?_,
          disjoint_rows _ _ (List.nodup_finRange _) ?_ ?_,?_⟩
  · intro c
    apply (cells_spec _).1.map
    rintro ⟨i,x⟩ ⟨j,y⟩ ne h
    obtain ⟨e,rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
    have same := congrArg (positionInClause (p:=p)) e
    simp only [position_occurrence] at same
    exact ne (Prod.ext same rfl)
  · intro i j x hx hy
    cases x with
    | inl pair =>
      exact ((picks_mem p d i pair.1 pair.2).mp hx).1.symm.trans ((picks_mem p d j _ _).mp hy).1
    | inr _ => simp [picks] at hx
  · intro g
    apply (List.nodup_finRange 4).map
    exact fun _ _ ne eq => ne (Prod.mk.inj (Sum.inr.inj eq)).2
  · intro g h x xg xh
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp xg
    obtain ⟨b,_,h⟩ := List.mem_map.mp xh
    exact (Prod.mk.inj (Sum.inr.inj h)).1.symm
  · intro x hx y hy
    obtain ⟨c,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨g,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    simp

def value (p : Input) (i : Occ p) (x : Color) : Bool := (x == 0) == sign p i

def dest (p : Input) (d : Mode) : Axis → Port p d → Node p d
  | .x, .inl (i,x) => .inl (occurrence (clauseOf i) x)
  | .y, .inl (i,_) => .inl i
  | .z, .inl (i,x) => .inl (if value p i x then i else next (owner p) i)
  | a, .inr (g,r) => .inr (g,privateCoordinate a r)

def number (p : Input) (d : Mode) : Node p d → Fin (order p d)
  | .inl i => ⟨i.val,by have := i.isLt; unfold order; omega⟩
  | .inr (g,j) => ⟨occurrenceCount p+2*g.val+j.val,by
      have := g.isLt; have := j.isLt; unfold order; omega⟩

theorem number_inj (p : Input) (d : Mode) (x y : Node p d)
    (same : number p d x = number p d y) : x = y := by
  have eq := congrArg Fin.val same
  rcases x with i | ⟨g,k⟩ <;> rcases y with j | ⟨h,l⟩ <;> simp only [number] at eq
  · exact congrArg Sum.inl (Fin.ext eq)
  · have := i.isLt; omega
  · have := j.isLt; omega
  · simp only [Sum.inr.injEq,Prod.mk.injEq]
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

theorem number_onto (p : Input) (d : Mode) (v : Fin (order p d)) : ∃ t, number p d t = v := by
  by_cases h : v.val < occurrenceCount p
  · exact ⟨.inl ⟨v.val,h⟩,rfl⟩
  · have hv := v.isLt
    unfold order at hv
    let j := v.val - occurrenceCount p
    refine ⟨.inr (⟨j/2,by dsimp [j]; omega⟩,⟨j%2,by omega⟩),Fin.ext ?_⟩
    change occurrenceCount p + 2*(j/2) + j%2 = v.val
    dsimp [j]
    omega

def triple (p : Input) (d : Mode) (r : Port p d) : MatchingPorts.Triple (order p d) (order p d) (order p d) :=
  (number p d (dest p d .x r),number p d (dest p d .y r),number p d (dest p d .z r))

theorem triple_inj (p : Input) (d : Mode) (r s : Port p d)
    (same : triple p d r = triple p d s) : r = s := by
  have hx := number_inj p d _ _ (congrArg Prod.fst same)
  have hy := number_inj p d _ _ (congrArg (fun t => t.2.1) same)
  have hz := number_inj p d _ _ (congrArg (fun t => t.2.2) same)
  rcases r with ⟨i,a⟩ | ⟨g,r⟩ <;> rcases s with ⟨j,b⟩ | ⟨h,s⟩ <;>
    simp only [dest,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at hx hy hz
  · have e := congrArg (positionInClause (p:=p)) hx
    simp only [position_occurrence] at e
    exact congrArg Sum.inl (Prod.ext hy e)
  · contradiction
  · contradiction
  · have row : MatchingBinaryMinimum.binaryPort.rows.get r = MatchingBinaryMinimum.binaryPort.rows.get s :=
      Prod.ext hx.2 (Prod.ext hy.2 hz.2)
    exact congrArg Sum.inr (Prod.ext hx.1 (Fin.ext (MatchingBinaryMinimum.binaryPort.distinct.getElem_inj.mp row)))

abbrev target (p : Input) (d : Mode) : Perfect where
  q := order p d
  rows := (tape p d).map (triple p d)
  distinct := (unique p d).map _ (fun i j ne eq => ne (triple_inj p d i j eq))

theorem tape_length (p : Input) (d : Mode) :
    (tape p d).length = 7*clauseCount p + 2*(if d = .strict ∧ 0 < clauseCount p then 1 else 0)
                         + 4*blocks p d := by
  have hs (ls : List (Cl p)) : (ls.flatMap (picks p d)).length =
      7*ls.length + 2*(ls.filter fun c => wide d c.val).length := by
    induction ls with
    | nil => simp
    | cons c cs ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      unfold picks
      rw [List.length_map,(cells_spec _).2]
      cases h : wide d c.val <;> simp [h] <;> omega
  have hp (ls : List (Block p d)) : (ls.flatMap (spare p d)).length = 4*ls.length := by
    induction ls with
    | nil => simp
    | cons g gs ih => rw [List.flatMap_cons,List.length_append,ih]; simp [spare]; omega
  have filt : ((List.finRange (clauseCount p)).filter fun c => wide d c.val).length =
      if d = .strict ∧ 0 < clauseCount p then 1 else 0 := by
    generalize clauseCount p = n
    cases n with
    | zero => simp
    | succ n =>
      rw [List.finRange_succ]
      cases d <;> simp [List.filter_cons,wide,List.filter_eq_nil_iff]
      intro a eq
      have e : a.val+1=0 := congrArg Fin.val eq
      omega
  rw [tape,List.length_append,hs,hp,List.length_finRange,List.length_finRange,filt]

theorem dimensions (p : Input) (d : Mode) :
    (target p d).q = 3*clauseCount p + 2*blocks p d ∧
    (target p d).rows.length = 7*clauseCount p + 2*(if d = .strict ∧ 0 < clauseCount p then 1 else 0)
                               + 4*blocks p d := by
  exact ⟨rfl,(List.length_map ..).trans (tape_length p d)⟩

end MatchingChoices
