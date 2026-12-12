import Physical
import NPFormal.BitCodes
import NPFormal.Composition
import NPFormal.SupportCompression
set_option autoImplicit false
set_option warningAsError true

namespace DeletionChoices
open NPFormal DeletionCycleGraph DeletionCycleSearch

abbrev Tape := List (List Nat)
def weight (ys : Tape) := (ys.map List.length).sum

/-- Each component carries its list of deleted local slots. With the tight
budget below, each list is forced to be a singleton, so ordering, range
and duplicate removal are automatic. -/
def hits (k : Kind) (r : Nat) (xs : List Nat) :=
  ∀ row, Eligible (adjacency k (gadget k r).es) k row →
    ∃ i ∈ row, i.val ∈ xs

def allHit (k : Kind) : List Nat → Tape → Prop
  | [], [] => True
  | r::rs, x::xs => hits k r x ∧ allHit k rs xs
  | _, _ => False

def options (rs : List Nat) := ∀ r ∈ rs, r=2 ∨ r=3 ∨ r=4 ∨ r=8

theorem floor (k : Kind) {rs : List Nat} (ok : options rs) {ys : Tape}
    (valid : allHit k rs ys) : rs.length ≤ weight ys := by
  induction rs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    cases ys with
    | nil => exact False.elim valid
    | cons x xs =>
      obtain ⟨hit,tail⟩ := (show hits k r x ∧ allHit k rs xs from valid)
      obtain ⟨row,hrow⟩ := (one_spec k _ r (concrete k r (ok _ List.mem_cons_self)).1).1
      obtain ⟨_,_,mem⟩ := hit row hrow
      have positive := List.length_pos_of_mem mem
      have rest := ih (fun _ m => ok _ (List.mem_cons_of_mem _ m)) tail
      simp only [weight,List.length_cons,List.map_cons,List.sum_cons] at rest ⊢
      omega

/-- A fixed kernel need only supply a lower bound on every feasible cut.
This also covers kernels without a solution. -/
theorem tight (k : Kind) {rs : List Nat} (ok : options rs) {ys : Tape}
    (valid : allHit k rs ys) (paid budget : Nat) (core : budget ≤ paid) :
    paid + weight ys ≤ budget + rs.length ↔ paid ≤ budget ∧ weight ys ≤ rs.length := by
  have := floor k ok valid
  omega

def live (k : Kind) (rs : List Nat) (ys : Tape) :=
  allHit k rs ys ∧ weight ys ≤ rs.length

abbrev Words (k : Kind) (rs : List Nat) := {ys // live k rs ys}

theorem cons_iff (k : Kind) {r : Nat} {rs : List Nat} (ok : options (r::rs))
    (x : List Nat) (xs : Tape) :
    live k (r::rs) (x::xs) ↔ (∃ i : Fin r, x = [i.val]) ∧ live k rs xs := by
  obtain ⟨⟨row,existsRow⟩,bound,legal⟩ := one_spec k _ r (concrete k r (ok _ List.mem_cons_self)).1
  simp only [live,allHit,weight,List.length_cons,List.map_cons,List.sum_cons]
  constructor
  · rintro ⟨⟨hit,tail⟩,le⟩
    have low := floor k (rs:=rs) (fun _ m => ok _ (List.mem_cons_of_mem _ m)) tail
    unfold weight at low
    obtain ⟨i,inRow,mem⟩ := hit row existsRow
    have shape : x = [i.val] := by
      cases x with
      | nil => simp at mem
      | cons a rest =>
        have : rest.length = 0 := by simp only [List.length_cons] at le; omega
        simp [List.length_eq_zero_iff.mp this] at mem ⊢
        exact mem.symm
    subst x
    have short : i.val < r := by
      apply (legal i).mp
      intro c hc
      obtain ⟨j,hj,h⟩ := hit c hc
      have eq := Fin.ext (List.mem_singleton.mp h)
      exact eq ▸ hj
    exact ⟨⟨⟨i.val,short⟩,rfl⟩,tail,by simp at le; omega⟩
  · rintro ⟨⟨i,rfl⟩,tail,le⟩
    let j : Fin (slots (gadget k r).n (gadget k r).es.length k) := ⟨i.val,by omega⟩
    exact ⟨⟨fun c hc => ⟨j,(legal j).mpr i.isLt _ hc,List.mem_singleton.mpr rfl⟩,tail⟩,
      by simp; omega⟩

def step (k : Kind) {r : Nat} {rs : List Nat} (ok : options (r::rs)) :
    WitnessEquiv (Words k rs × Fin r) (Words k (r::rs)) where
  encode w := ⟨[w.2.val]::w.1.val,(cons_iff k ok ..).mpr ⟨⟨w.2,rfl⟩,w.1.property⟩⟩
  decode w := by
    obtain ⟨_ | ⟨x,xs⟩,hw⟩ := w
    · exact False.elim hw.1
    have h := (cons_iff k ok x xs).mp hw
    exact (⟨xs,h.2⟩,⟨x.headD 0,by obtain ⟨i,rfl⟩ := h.1; exact i.isLt⟩)
  decode_encode _ := rfl
  encode_decode w := by
    obtain ⟨_ | ⟨x,xs⟩,hw⟩ := w
    · exact False.elim hw.1
    obtain ⟨i,rfl⟩ := ((cons_iff k ok x xs).mp hw).1
    rfl

def zero (k : Kind) : WitnessEquiv (Fin 1) (Words k []) where
  encode _ := ⟨[],by exact ⟨True.intro,Nat.le_refl _⟩⟩
  decode _ := 0
  decode_encode i := by apply Fin.ext; simp
  encode_decode w := by
    obtain ⟨_ | ⟨x,xs⟩,hw⟩ := w
    · rfl
    · exact False.elim hw.1

def unrank (k : Kind) : (rs : List Nat) → options rs → WitnessEquiv (Fin rs.prod) (Words k rs)
  | [],_ => zero k
  | r::rs,ok =>
    let positive : 0 < r := by have := ok r List.mem_cons_self; omega
    let recur := unrank k rs (fun _ m => ok _ (List.mem_cons_of_mem _ m))
    (WitnessEquiv.finCast (show (r::rs).prod = rs.prod*r from Nat.mul_comm ..)).trans
      ((WitnessEquiv.finProduct rs.prod r positive).symm.trans
        ((recur.product (.refl _)).trans (step k ok)))

abbrev Free (a : Nat) := Fin a → Bool

def codec (k : Kind) (a : Nat) (s : Bool) :
    WitnessEquiv (Free a × Fin (factor (family k) a s)) (Words k (plan (family k) a s)) :=
  let d := factor (family k) a s
  let eq := sharp (family k) false a s
  let pair : WitnessEquiv (Free a × Fin d) (Fin d × Free a) :=
    ⟨Prod.swap,Prod.swap,fun _ => rfl,fun _ => rfl⟩
  pair.trans (((WitnessEquiv.refl _).product (BitCodes.equivalence a)).trans
    ((WitnessEquiv.finProduct d (2^a) (Nat.pow_pos (by decide))).trans
      ((WitnessEquiv.finCast ((Nat.mul_comm d _).trans eq.1.symm)).trans
        (unrank k _ eq.2.2))))

/-- Compose with any bijective kernel and a splitting of source words. -/
def attach {S U K : Type} (k : Kind) (a : Nat) (s : Bool)
    (split : WitnessEquiv S (U × Free a)) (base : WitnessEquiv U K) :
    WitnessEquiv (S × Fin (factor (family k) a s)) (K × Words k (plan (family k) a s)) :=
  (split.product (.refl _)).trans ((WitnessEquiv.assoc _ _ _).trans (base.product (codec k a s)))

theorem decision {S U K : Type} {a : Nat}
    (split : WitnessEquiv S (U × Free a)) (base : WitnessEquiv U K) :
    Nonempty S ↔ Nonempty K :=
  ⟨fun ⟨w⟩ => ⟨base.encode (split.encode w).1⟩,
   fun ⟨w⟩ => ⟨split.decode (base.decode w,fun _ => false)⟩⟩

/-- The deletion budget belongs to the whole disjoint union. The only
kernel hypothesis besides the base bijection is its payment floor. -/
def Joined {X : Type} (P : X → Prop) (cost : X → Nat) (budget : Nat) (k : Kind)
    (rs : List Nat) := {w : X × Tape // P w.1 ∧ allHit k rs w.2 ∧
      cost w.1 + weight w.2 ≤ budget + rs.length}

def join {X : Type} (P : X → Prop) (cost : X → Nat) (budget : Nat)
    (low : ∀ x, P x → budget ≤ cost x) (k : Kind) (rs : List Nat) (ok : options rs) :
    WitnessEquiv ({x // P x ∧ cost x ≤ budget} × Words k rs) (Joined P cost budget k rs) where
  encode w := ⟨(w.1.val,w.2.val),w.1.property.1,w.2.property.1,
    Nat.add_le_add w.1.property.2 w.2.property.2⟩
  decode w :=
    let good := w.property
    let fit := (tight k ok good.2.1 _ _ (low _ good.1)).mp good.2.2
    (⟨w.val.1,good.1,fit.1⟩,⟨w.val.2,good.2.1,fit.2⟩)
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem count_law {S U X : Type} [BEq S] [LawfulBEq S]
    (k : Kind) (a : Nat) (s : Bool)
    (P : X → Prop) (cost : X → Nat) (budget : Nat)
    (low : ∀ x, P x → budget ≤ cost x)
    (split : WitnessEquiv S (U × Free a))
    (base : WitnessEquiv U {x // P x ∧ cost x ≤ budget})
    (src : Enumeration S) (dst : Enumeration (Joined P cost budget k (plan (family k) a s))) :
    dst.values.length = src.values.length * factor (family k) a s ∧
    dst.values.length / factor (family k) a s = src.values.length := by
  let paired := ((attach k a s split base).trans
    (join P cost budget low k _ (sharp (family k) false a s).2.2)).symm
  have pos : 0 < factor (family k) a s := by unfold factor; split <;> (repeat' split) <;> decide
  exact ⟨uniform_count_eq paired src dst,uniform_count_recover paired pos src dst⟩

theorem contracts (k : Kind) (a : Nat) :
    factor (family k) a false = 1 ∧
    (factor (family k) a true = 2 ∨ factor (family k) a true = 3) := by
  simp [factor]

open SupportCompression CountCubes
open GadgetSubstitution hiding Kind

/-- Instantiation on the support of an actual normalized signed CNF. A
nonempty support is needed for the default index in the renaming. -/
def fromCNF {n : Nat} {K : Type} (rows : Formula (Fin n)) (k : Kind) (s : Bool)
    (hasVar : 0 < size (occurs rows))
    (base : WitnessEquiv {w // evaluate .cnf (compress (occurs rows) hasVar rows) w = true} K) :
    let a := size (fun i => !(occurs rows i))
    WitnessEquiv ({w // evaluate .cnf rows w = true} × Fin (factor (family k) a s))
      (K × Words k (plan (family k) a s)) :=
  attach k _ s (modelEquiv (occurs rows) hasVar rows (all_used rows)) base

/-- With no clauses every variable is free. -/
def unconstrained (n : Nat) (k : Kind) (s : Bool) :
    WitnessEquiv ({w : Fin n → Bool // evaluate .cnf [] w = true} × Fin (factor (family k) n s))
      (Words k (plan (family k) n s)) :=
  let empty : WitnessEquiv {w : Fin n → Bool // evaluate .cnf [] w = true} (Free n) :=
    ⟨Subtype.val, fun w => ⟨w,rfl⟩,fun _ => rfl,fun _ => rfl⟩
  (empty.product (.refl _)).trans (codec k n s)

end DeletionChoices
