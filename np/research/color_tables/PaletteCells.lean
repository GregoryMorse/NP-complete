import PaletteLayout
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PaletteCells
open PaletteLayout PaletteOR

def negEdges {n : Nat} (p : Plan n) (a : Port p) : List (PaletteLayout.Edge (p.dim+1)) :=
  [across (anchor p.pins 2) 0,across a.coord 0]

def negWord {n : Nat} {p : Plan n} (a : Port p) (b : Fin n → Bool) : Fin 1 → Color :=
  fun _ => bit (!(a.evaluate b))

theorem negLaw {n : Nat} {p : Plan n} (a : Port p) (w : Fin (p.dim+1) → Color)
    (old : accepted p.pins p.edges (front w)) :
    proper (negEdges p a) w ↔ tail w=negWord a (p.project (front w)) := by
  have anchorValue := old.1 2
  have arg := port_value a (front w) old
  change w ((anchor p.pins 2).castAdd 1)=2 at anchorValue
  change w (a.coord.castAdd 1)=_ at arg
  simp only [negEdges,proper,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,across,anchorValue,arg]
  let t := a.evaluate (p.project (front w))
  let c := w ((0 : Fin 1).natAdd p.dim)
  have h : (2≠c ∧ bit t≠c) ↔ c=bit (!t) :=
    (by decide : ∀ (t : Bool) (c : Color),(2≠c ∧ bit t≠c) ↔ c=bit (!t)) t c
  rw [h]
  constructor
  · intro atZero
    funext i
    have eq : i=0 := Fin.ext (by have fit := i.isLt; change i.val=0; omega)
    subst i
    exact atZero
  · exact fun eq => congrFun eq 0

def pushNeg {n : Nat} (p : Plan n) (a : Port p) : Plan n :=
  append p (negEdges p a) (negWord a) (negLaw a)

def negPort {n : Nat} {p : Plan n} (a : Port p) : Port (pushNeg p a) :=
  ⟨(0 : Fin 1).natAdd p.dim,Nat.le_trans p.pins (Nat.le_add_right _ _),
    fun b => !(a.evaluate b),by intro b; exact join_fresh _ _ _⟩

def liftNeg {n : Nat} {p : Plan n} (a b : Port p) : Port (pushNeg p a) := b.lift

def orEdges {n : Nat} (p : Plan n) (a b : Port p) : List (PaletteLayout.Edge (p.dim+4)) :=
  [across (anchor p.pins 2) 0,
   across (anchor p.pins 0) 1,across (anchor p.pins 1) 2,
   across a.coord 1,across a.coord 2,across b.coord 3,
   inside 0 2 (by decide),inside 0 3 (by decide),inside 1 2 (by decide),inside 2 3 (by decide)]

def orWord {n : Nat} {p : Plan n} (a b : Port p) (w : Fin n → Bool) : Fin 4 → Color :=
  fresh (a.evaluate w) (b.evaluate w)

theorem orLaw {n : Nat} {p : Plan n} (a b : Port p) (w : Fin (p.dim+4) → Color)
    (old : accepted p.pins p.edges (front w)) :
    proper (orEdges p a b) w ↔ tail w=orWord a b (p.project (front w)) := by
  let x := a.evaluate (p.project (front w))
  let y := b.evaluate (p.project (front w))
  let u := tail (n:=p.dim) w
  have aRead : w (a.coord.castAdd 4)=bit x := port_value a (front w) old
  have bRead : w (b.coord.castAdd 4)=bit y := port_value b (front w) old
  have pin (i : Color) : w ((anchor p.pins i).castAdd 4)=i := old.1 i
  have readFresh (i : Fin 4) : w (i.natAdd p.dim)=u i := rfl
  rw [show orWord a b (p.project (front w))=fresh x y from rfl,← full_cell]
  simp only [orEdges,proper,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    across,inside,aRead,bRead,pin,readFresh,PaletteOR.respects,PaletteOR.edges,PaletteOR.word]
  exact and_congr (ne_comm) Iff.rfl

def pushOr {n : Nat} (p : Plan n) (a b : Port p) : Plan n :=
  append p (orEdges p a b) (orWord a b) (orLaw a b)

def orPort {n : Nat} {p : Plan n} (a b : Port p) : Port (pushOr p a b) :=
  ⟨(0 : Fin 4).natAdd p.dim,Nat.le_trans p.pins (Nat.le_add_right _ _),
    fun w => a.evaluate w || b.evaluate w,by intro w; exact join_fresh _ _ _⟩

def liftOr {n : Nat} {p : Plan n} (a b c : Port p) : Port (pushOr p a b) := c.lift

def terminal {n : Nat} (p : Plan n) (a : Port p) : PaletteLayout.Edge p.dim :=
  ⟨anchor p.pins 0,a.coord,Nat.lt_of_lt_of_le (by decide : 0<3) a.beyond⟩

theorem terminalLaw {n : Nat} {p : Plan n} (a : Port p)
    (w : Fin n → Bool) (prior : p.valid w=true) :
    proper [terminal p a] (p.word w) ↔ a.evaluate w=true := by
  have pin := (word_accepted p w prior).1 0
  simp [proper,terminal,pin,a.faithful]
  cases a.evaluate w <;> decide

def assertTrue {n : Nat} (p : Plan n) (a : Port p) : Plan n :=
  restrict p [terminal p a] a.evaluate (terminalLaw a)

end NPFormal.PaletteCells
