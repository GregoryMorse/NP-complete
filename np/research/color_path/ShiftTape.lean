import ShiftCapacity
import PaletteSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace ColorPath
open NPFormal
open PaletteOR (Color bit)

open PaletteLayout
open PaletteTape (Tape lookup hit)

variable {n : Nat}

structure Run (n : Nat) where
  tape : Tape n
  coord : Fin tape.plan.dim
  test : (Fin n → Bool) → Bool
  apart : ∀ l, coord≠(lookup tape l).coord
  read : ∀ w, accepted tape.plan.pins tape.plan.edges w →
    w coord=state (test (tape.plan.project w))

def startRun (t : Tape n) : Run n :=
  ⟨t,anchor t.plan.pins 1,fun _ => false,fun l => by
    have lower := (lookup t l).beyond
    exact fun eq => by rw [← eq] at lower; exact (by decide : ¬3≤1) lower,
    fun _ h => h.1 1⟩

def edges (r : Run n) (l : Literal n) : List (PaletteLayout.Edge (r.tape.plan.dim+2)) :=
  [across r.coord 0,across (lookup r.tape l).coord 0,across (lookup r.tape l).coord 1,
   across (anchor r.tape.plan.pins 0) 1,inside 0 1 (by decide)]

def colors (r : Run n) (l : Literal n) (w : Fin n → Bool) (i : Fin 2) : Color :=
  let b := (lookup r.tape l).evaluate w
  if i=0 then middle (r.test w) b else state (r.test w || b)

theorem localLaw (r : Run n) (l : Literal n) (w : Fin (r.tape.plan.dim+2) → Color)
    (old : accepted r.tape.plan.pins r.tape.plan.edges (front w)) :
    proper (edges r l) w ↔ tail w=colors r l (r.tape.plan.project (front w)) := by
  let d := r.tape.plan.dim
  let x := r.tape.plan.project (front w)
  let a := r.test x
  let b := (lookup r.tape l).evaluate x
  have ra : w (r.coord.castAdd 2)=state a := r.read _ old
  have rb : w ((lookup r.tape l).coord.castAdd 2)=bit b := port_value _ _ old
  have zero : w ((anchor r.tape.plan.pins 0).castAdd 2)=0 := old.1 0
  simp only [proper,edges,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    across,inside,ra,rb,zero]
  rw [transition]
  change ((tail (n:=d) w 0=middle a b) ∧ tail (n:=d) w 1=state (a || b)) ↔ tail w=colors r l x
  constructor
  · intro h
    funext i
    rcases (by decide : ∀ j : Fin 2,j=0 ∨ j=1) i with hi|hi
    · subst i; exact h.1
    · subst i; exact h.2
  · intro h
    exact ⟨congrFun h 0,congrFun h 1⟩

def next (r : Run n) (l : Literal n) : Run n :=
  let p := r.tape.plan
  let q := PaletteLayout.append p (edges r l) (colors r l) (localLaw r l)
  let t : Tape n := ⟨q,fun i b => (r.tape.ports i b).lift⟩
  ⟨t,(1 : Fin 2).natAdd p.dim,fun x => r.test x || (lookup r.tape l).evaluate x,
    fun m => by
      intro eq
      have impossible : p.dim+1=(lookup r.tape m).coord.val := congrArg Fin.val eq
      have below : (lookup r.tape m).coord.val<p.dim := (lookup r.tape m).coord.isLt
      omega,
    fun w h => by
      have same := ((q.exact w).mp h).2
      exact (congrFun same ((1 : Fin 2).natAdd p.dim)).symm.trans
        (join_fresh (p.word (q.project w)) (colors r l (q.project w)) 1)⟩

def path (r : Run n) : List (Literal n) → Run n
  | [] => r
  | l::ls => path (next r l) ls

theorem path_spec (r : Run n) (ls : List (Literal n)) (w : Fin n → Bool) :
    let q := path r ls
    q.tape.plan.valid w=r.tape.plan.valid w ∧
    (∀ m,(lookup q.tape m).evaluate w=(lookup r.tape m).evaluate w) ∧
    q.test w=(r.test w || hit r.tape w ls) := by
  induction ls generalizing r with
  | nil => simp [path,hit]
  | cons l ls ih =>
    have h := ih (next r l)
    exact ⟨h.1,h.2.1,h.2.2.trans (by
      change ((r.test w || (lookup r.tape l).evaluate w) || hit r.tape w ls)=_
      simp only [hit,List.any_cons,Bool.or_assoc])⟩

def acceptance (r : Run n) (l : Literal n) (w : Fin n → Bool) :=
  !(lookup r.tape l).evaluate w || r.test w

def lastEdge (r : Run n) (l : Literal n) :=
  PaletteTrim.orient r.coord (lookup r.tape l).coord (r.apart l)

theorem checkLast (r : Run n) (l : Literal n) (w : Fin n → Bool) (ok : r.tape.plan.valid w=true) :
    proper [lastEdge r l] (r.tape.plan.word w) ↔ acceptance r l w=true := by
  have read := r.read _ (word_accepted _ _ ok)
  rw [r.tape.plan.projects] at read
  simp only [proper,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    lastEdge,PaletteTrim.orient_proper,read,Port.faithful,acceptance]
  exact (by decide : ∀ a b,state a≠bit b ↔ (!b || a)=true) _ _

def close (r : Run n) (l : Literal n) : Tape n :=
  ⟨PaletteLayout.restrict r.tape.plan [lastEdge r l] (acceptance r l) (checkLast r l),
    fun i b => (r.tape.ports i b).keep⟩

def finish (t : Tape n) : List (Literal n) → Tape n
  | [] => t
  | l::ls => close (path (startRun t) ls) l

def testRow (t : Tape n) (w : Fin n → Bool) : List (Literal n) → Bool
  | [] => false
  | l::ls => !(lookup t l).evaluate w || hit t w ls

theorem finish_spec (t : Tape n) (row : List (Literal n)) (w : Fin n → Bool) (live : row≠[]) :
    (finish t row).plan.valid w=(t.plan.valid w && testRow t w row) ∧
    ∀ m,(lookup (finish t row) m).evaluate w=(lookup t m).evaluate w := by
  cases row with
  | nil => contradiction
  | cons l ls =>
    let q := path (startRun t) ls
    have h := path_spec (startRun t) ls w
    refine ⟨?_,h.2.1⟩
    change (q.tape.plan.valid w && (!(lookup q.tape l).evaluate w || q.test w))=_
    rw [h.1,h.2.1,h.2.2]
    simp only [testRow,startRun,Bool.false_or]

def emit (t : Tape n) : List (List (Literal n)) → Tape n
  | [] => t
  | row::rs => emit (finish t row) rs

theorem emit_spec (t : Tape n) (rows : List (List (Literal n))) (w : Fin n → Bool) (live : []∉rows) :
    (emit t rows).plan.valid w=(t.plan.valid w && rows.all (testRow t w)) := by
  induction rows generalizing t with
  | nil => simp [emit]
  | cons r rs ih =>
    have head : r≠[] := by intro eq; exact live (eq ▸ List.mem_cons_self)
    have tail : []∉rs := fun h => live (List.mem_cons_of_mem _ h)
    have h := finish_spec t r w head
    rw [emit,ih _ tail,h.1,List.all_cons,Bool.and_assoc]
    have same : testRow (finish t r) w=testRow t w := by
      funext a
      cases a with
      | nil => rfl
      | cons k ks =>
        simp only [testRow,h.2,hit]
    rw [same]

end ColorPath
