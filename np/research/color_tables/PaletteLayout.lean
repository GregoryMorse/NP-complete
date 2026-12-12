import PaletteOR
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PaletteLayout
open PaletteOR (Color bit readBit read_bit bit_read)

structure Edge (n : Nat) where
  lo : Fin n
  hi : Fin n
  lt : lo.val<hi.val

def Edge.keep {n h : Nat} (e : Edge n) : Edge (n+h) := ⟨e.lo.castAdd h,e.hi.castAdd h,e.lt⟩

def across {n h : Nat} (old : Fin n) (new : Fin h) : Edge (n+h) :=
  ⟨old.castAdd h,new.natAdd n,by have fit := old.isLt; change old.val<n+new.val; omega⟩

def inside {n h : Nat} (a b : Fin h) (ordered : a.val<b.val) : Edge (n+h) :=
  ⟨a.natAdd n,b.natAdd n,Nat.add_lt_add_left ordered n⟩

def proper {n : Nat} (es : List (Edge n)) (w : Fin n → Color) : Prop :=
  ∀ e∈es,w e.lo≠w e.hi

theorem proper_append {n : Nat} (es fs : List (Edge n)) (w : Fin n → Color) :
    proper (es++fs) w ↔ proper es w ∧ proper fs w := by
  simp [proper,List.mem_append,or_imp,forall_and]

def anchor {n : Nat} (enough : 3≤n) (i : Fin 3) : Fin n := Fin.castLE enough i

def accepted {n : Nat} (enough : 3≤n) (es : List (Edge n)) (w : Fin n → Color) : Prop :=
  (∀ i,w (anchor enough i)=i) ∧ proper es w

structure Plan (n : Nat) where
  dim : Nat
  pins : 3≤dim
  edges : List (Edge dim)
  valid : (Fin n → Bool) → Bool
  word : (Fin n → Bool) → Fin dim → Color
  project : (Fin dim → Color) → Fin n → Bool
  projects : ∀ b, project (word b)=b
  exact : ∀ w, accepted pins edges w ↔ valid (project w)=true ∧ word (project w)=w

structure Port {n : Nat} (p : Plan n) where
  coord : Fin p.dim
  beyond : 3≤coord.val
  evaluate : (Fin n → Bool) → Bool
  faithful : ∀ b,p.word b coord=bit (evaluate b)

abbrev join {n h : Nat} (a : Fin n → Color) (b : Fin h → Color) :=
  (PrivateLayout.join n h Color).encode (a,b)

def front {n h : Nat} (w : Fin (n+h) → Color) : Fin n → Color := fun i => w (i.castAdd h)

def tail {n h : Nat} (w : Fin (n+h) → Color) : Fin h → Color := fun i => w (i.natAdd n)

@[simp] theorem join_front {n h : Nat} (a : Fin n → Color) (b : Fin h → Color) : front (join a b)=a :=
  congrArg Prod.fst ((PrivateLayout.join n h Color).decode_encode (a,b))

@[simp] theorem join_tail {n h : Nat} (a : Fin n → Color) (b : Fin h → Color) : tail (join a b)=b :=
  congrArg Prod.snd ((PrivateLayout.join n h Color).decode_encode (a,b))

@[simp] theorem join_keep {n h : Nat} (a : Fin n → Color) (b : Fin h → Color) (i : Fin n) :
    join a b (i.castAdd h)=a i := congrFun (join_front a b) i

@[simp] theorem join_fresh {n h : Nat} (a : Fin n → Color) (b : Fin h → Color) (i : Fin h) :
    join a b (i.natAdd n)=b i := congrFun (join_tail a b) i

theorem keep_proper {n h : Nat} (es : List (Edge n)) (w : Fin (n+h) → Color) :
    proper (es.map (Edge.keep (h:=h))) w ↔ proper es (front w) := by
  simp [proper,front,Edge.keep]

theorem accepted_join {n h : Nat} (pins : 3≤n) (es : List (Edge n)) (fs : List (Edge (n+h)))
    (w : Fin (n+h) → Color) :
    accepted (Nat.le_trans pins (Nat.le_add_right n h)) (es.map Edge.keep++fs) w ↔
      accepted pins es (front w) ∧ proper fs w := by
  unfold accepted
  rw [proper_append,keep_proper]
  exact and_assoc.symm

def append {n h : Nat} (p : Plan n) (fs : List (Edge (p.dim+h))) (new : (Fin n → Bool) → Fin h → Color)
    (law : ∀ w, accepted p.pins p.edges (front w) → (proper fs w ↔ tail w=new (p.project (front w)))) : Plan n where
  dim := p.dim+h
  pins := Nat.le_trans p.pins (Nat.le_add_right _ _)
  edges := p.edges.map Edge.keep++fs
  valid := p.valid
  word b := join (p.word b) (new b)
  project w := p.project (front w)
  projects b := by rw [join_front,p.projects]
  exact w := by
    rw [accepted_join p.pins]
    have old := p.exact (front w)
    have combined := (PrivateLayout.join p.dim h Color).encode_decode w
    change join (front w) (tail w)=w at combined
    constructor
    · rintro ⟨head,last⟩
      obtain ⟨ok,same⟩ := old.mp head
      have tailEq := (law w head).mp last
      refine ⟨ok,?_⟩
      rw [same,← tailEq,combined]
    · rintro ⟨ok,all⟩
      have same := congrArg (front (h:=h)) all
      have tailEq := congrArg (tail (n:=p.dim)) all
      rw [join_front] at same
      rw [join_tail] at tailEq
      have head := old.mpr ⟨ok,same⟩
      exact ⟨head,(law w head).mpr tailEq.symm⟩

def restrict {n : Nat} (p : Plan n) (fs : List (Edge p.dim)) (test : (Fin n → Bool) → Bool)
    (law : ∀ b,p.valid b=true → (proper fs (p.word b) ↔ test b=true)) : Plan n where
  dim := p.dim
  pins := p.pins
  edges := p.edges++fs
  valid b := p.valid b && test b
  word := p.word
  project := p.project
  projects := p.projects
  exact w := by
    have old := p.exact w
    change accepted p.pins (p.edges++fs) w ↔ _
    rw [accepted,proper_append,← and_assoc]
    change accepted p.pins p.edges w ∧ proper fs w ↔ _
    rw [old,Bool.and_eq_true]
    constructor
    · rintro ⟨⟨good,same⟩,rows⟩
      have clean : proper fs (p.word (p.project w)) := by rw [same]; exact rows
      exact ⟨⟨good,(law _ good).mp clean⟩,same⟩
    · rintro ⟨⟨good,guard⟩,same⟩
      exact ⟨⟨good,same⟩,same ▸ (law _ good).mpr guard⟩

def initialEdges (n : Nat) : List (Edge (3+n)) :=
  (List.finRange n).map (across (2 : Fin 3))

def start (n : Nat) : Plan n where
  dim := 3+n
  pins := Nat.le_add_right 3 n
  edges := initialEdges n
  valid _ := true
  word b := join id (fun i => bit (b i))
  project w i := readBit (w (i.natAdd 3))
  projects b := by funext i; simp [read_bit]
  exact w := by
    change accepted _ (initialEdges n) w ↔ true=true ∧ join id (fun i => bit (readBit (tail w i)))=w
    have all := (PrivateLayout.join 3 n Color).encode_decode w
    change join (front w) (tail w)=w at all
    have shape : accepted (Nat.le_add_right 3 n) (initialEdges n) w ↔
        front w=id ∧ ∀ i,tail w i≠2 := by
      simp [accepted,anchor,proper,initialEdges,across,front,tail,funext_iff,ne_comm]
      change ((∀ i : Fin 3,w (i.castAdd n)=i) ∧ ∀ a : Fin n,w (a.natAdd 3)≠w ((2 : Fin 3).castAdd n)) ↔ _
      exact and_congr_right (fun frame => by rw [frame 2])
    rw [shape]
    constructor
    · rintro ⟨old,new⟩
      have p : (fun i => bit (readBit (tail w i)))=tail w := funext (fun i => bit_read _ (new i))
      rw [p,← old,all]
      exact ⟨rfl,rfl⟩
    · rintro ⟨_,eq⟩
      refine ⟨(congrArg (front (h:=n)) eq).symm.trans ?_,?_⟩
      · exact join_front _ _
      · intro i
        have same := congrFun (congrArg (tail (n:=3)) eq) i
        rw [join_tail] at same
        rw [← same]
        cases readBit (tail w i) <;> decide

def input {n : Nat} (i : Fin n) : Port (start n) :=
  ⟨i.natAdd 3,Nat.le_add_right _ _,(· i),by intro b; exact join_fresh _ _ _⟩

def Port.lift {n h : Nat} {p : Plan n} (a : Port p) {fs : List (Edge (p.dim+h))}
    {new : (Fin n → Bool) → Fin h → Color} {law} : Port (append p fs new law) :=
  ⟨a.coord.castAdd h,a.beyond,a.evaluate,by intro w; exact (join_keep _ _ _).trans (a.faithful w)⟩

def Port.keep {n : Nat} {p : Plan n} (a : Port p) {fs : List (Edge p.dim)}
    {test : (Fin n → Bool) → Bool} {law} : Port (restrict p fs test law) :=
  ⟨a.coord,a.beyond,a.evaluate,a.faithful⟩

theorem port_value {n : Nat} {p : Plan n} (a : Port p) (w : Fin p.dim → Color) (ok : accepted p.pins p.edges w) :
    w a.coord=bit (a.evaluate (p.project w)) :=
  (congrFun ((p.exact w).mp ok).2 a.coord).symm.trans (a.faithful _)

theorem word_accepted {n : Nat} (p : Plan n) (b : Fin n → Bool) (valid : p.valid b=true) :
    accepted p.pins p.edges (p.word b) :=
  (p.exact _).mpr (by rw [p.projects]; exact ⟨valid,rfl⟩)

end NPFormal.PaletteLayout
