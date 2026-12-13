import ExactOnePositiveIndex
import NPFormal.Composition

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace PositiveBank
open NPFormal NPFormal.TripleBridge NPFormal.ExactOnePositiveIndex

variable {n : Nat}

def changeBit (f b : Bool) := if f then !b else b
def switch (f : Fin n → Bool) (x : Fin n → Bool) := fun i => changeBit (f i) (x i)
def lit (f : Fin n → Bool) (l : Literal n) : Literal n :=
  ⟨l.index,changeBit (f l.index) l.positive⟩
def triple (f : Fin n → Bool) (t : Triple n) : Triple n :=
  ⟨lit f t.first,lit f t.second,lit f t.third⟩
def recode (p : Input) (f : Fin p.n → Bool) : Input := ⟨p.n,p.tape.map (triple f)⟩

def occurs (p : Input) (i : Fin p.n) (b : Bool) :=
  p.tape.any fun t => t.literals.any fun l => l.index == i && l.positive == b

def flips (p : Input) := fun i => occurs p i false && !occurs p i true
def mixed (p : Input) := (List.finRange p.n).filter fun i => occurs p i true && occurs p i false

theorem involution (f x : Fin n → Bool) : switch f (switch f x) = x := by
  funext i
  cases h : f i <;> simp [switch,changeBit,h]

theorem literal_eval (f x : Fin n → Bool) (l : Literal n) :
    (lit f l).eval (switch f x) = l.eval x := by
  cases h : f l.index <;> cases b : l.positive <;> simp [lit,switch,Literal.eval,changeBit,h,b]

theorem semantics (p : Input) (f x : Fin p.n → Bool) :
    accepts .exactOne (recode p f) (switch f x) = accepts .exactOne p x := by
  simp [accepts,recode,triple,Function.comp_def,TripleBridge.holds,literal_eval,Kind.normalized,pin,satisfied]
  rfl

theorem labels (p : Input) (f : Fin p.n → Bool) :
    negativeLabels (recode p f) = (List.finRange p.n).filter fun i => occurs p i (f i) := by
  have eq (i : Fin p.n) (l : Literal p.n) :
      (!((lit f l).positive) && ((lit f l).index == i)) = ((l.index == i) && l.positive == f i) := by
    by_cases h : l.index = i
    · cases h1 : f i <;> cases h2 : l.positive <;> simp [lit,changeBit,h,h1,h2]
    · simp [lit,show (l.index == i) = false from beq_eq_false_iff_ne.mpr h]
  unfold negativeLabels inputRows
  simp only [recode,List.map_map,List.any_map,Function.comp_def]
  apply congrArg (List.filter · (List.finRange p.n))
  funext i
  unfold occurs
  apply congrArg p.tape.any
  funext t
  change (((triple f t).literals.any fun l => !l.positive && (l.index == i))) = _
  simp only [triple,Triple.literals,List.any_cons,List.any_nil,eq]

theorem mixed_labels (p : Input) : negativeLabels (recode p (flips p)) = mixed p := by
  rw [labels]
  unfold mixed
  apply congrArg (List.filter · (List.finRange p.n))
  funext i
  cases a : occurs p i false <;> cases b : occurs p i true <;> simp [flips,a,b]

theorem least_labels (p : Input) (f : Fin p.n → Bool) :
    (mixed p).length ≤ (negativeLabels (recode p f)).length := by
  rw [labels]
  have nd : (mixed p).Nodup := (List.nodup_finRange _).filter _
  apply nd.length_le_of_subset
  intro i hi
  obtain ⟨mem,h⟩ := List.mem_filter.mp hi
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact List.mem_filter.mpr ⟨mem,by cases f i <;> assumption⟩

theorem unique_owners (p : Input) (i j : Fin (negativeLabels p).length)
    (same : (slots p).owner i = (slots p).owner j) : i = j := by
  have nd : (negativeLabels p).Nodup := (List.nodup_finRange _).filter _
  exact Fin.ext (nd.getElem_inj.mp same)

abbrev Signed := sourceProblem .exactOne
abbrev Positive := sourceProblem .positiveExactOne

theorem reverse_semantics (p : Input) (f x : Fin p.n → Bool) :
    accepts .exactOne p (switch f x) = accepts .exactOne (recode p f) x := by
  exact (semantics p f (switch f x)).symm.trans
    (congrArg (fun y : Fin p.n → Bool => accepts .exactOne (recode p f) y) (involution f x))

def phase : ParsimoniousReduction Signed Signed where
  map s := ⟨recode s.val (flips s.val),rfl⟩
  witnesses s := {
    encode w := ⟨switch (flips s.val) w.val,(semantics _ _ _).trans w.property⟩
    decode w := ⟨switch (flips s.val) w.val,(reverse_semantics s.val _ _).trans w.property⟩
    decode_encode _ := Subtype.ext (involution _ _)
    encode_decode _ := Subtype.ext (involution _ _)
  }

def compact := phase.trans ExactOnePositiveIndex.exact

def helpers (r : Nat) := if r = 0 then 0 else 2
def guards (r : Nat) := if r = 0 then 0 else r+1

theorem size (s : Signed.Instance) :
    let r := (mixed s.val).length
    ((compact.map s).val.n,(compact.map s).val.tape.length) =
      (s.val.n+r+helpers r,s.val.tape.length+guards r) := by
  have eq := target_size (recode s.val (flips s.val))
  rw [mixed_labels] at eq
  refine eq.trans ?_
  simp only [recode,List.length_map]
  generalize (mixed s.val).length = r
  cases r <;> simp [helpers,guards,recode,Nat.add_assoc]

end PositiveBank
