import NPFormal.PrivateLayout
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace NPFormal.PaletteOR

abbrev Color := Fin 3
abbrev Edge := Fin 9 × Fin 9

def bit : Bool → Color
  | false => 0
  | true => 1

def readBit (c : Color) : Bool := c==1

theorem read_bit (b : Bool) : readBit (bit b)=b := by cases b <;> decide

theorem bit_read (c : Color) (h : c≠2) : bit (readBit c)=c := by
  exact (by decide : ∀ c : Color,c≠2 → bit (readBit c)=c) c h

def edges : List Edge := [(0,6),(1,7),(3,6),(3,7),(4,8),(5,7),(5,8),(6,7),(7,8)]

def word (a b z h₁ h₂ h₃ : Color) (i : Fin 9) : Color :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => a
  | 4 => b
  | 5 => z
  | 6 => h₁
  | 7 => h₂
  | _ => h₃

def helpers : Bool → Bool → Color × Color × Color
  | false,false => (1,2,1)
  | false,true => (1,2,0)
  | true,_ => (2,0,2)

def respects (es : List Edge) (w : Fin 9 → Color) : Prop :=
  ∀ e∈es,w e.1≠w e.2

instance (es : List Edge) (w : Fin 9 → Color) : Decidable (respects es w) := by
  unfold respects
  infer_instance

theorem kernel : ∀ (a b z : Bool) (x y t : Color),
    respects edges (word (bit a) (bit b) (bit z) x y t) ↔
      z=(a || b) ∧ (x,y,t)=helpers a b := by decide +kernel

def fresh (a b : Bool) (i : Fin 4) : Color :=
  match i.val with
  | 0 => bit (a || b)
  | 1 => (helpers a b).1
  | 2 => (helpers a b).2.1
  | _ => (helpers a b).2.2

theorem full_cell (a b : Bool) (w : Fin 4 → Color) :
    (w 0≠2 ∧ respects edges (word (bit a) (bit b) (w 0) (w 1) (w 2) (w 3))) ↔ w=fresh a b := by
  constructor
  · rintro ⟨domain,ok⟩
    rw [← bit_read (w 0) domain] at ok
    have h := (kernel a b (readBit (w 0)) (w 1) (w 2) (w 3)).mp ok
    have first : w 0=bit (a || b) := (bit_read (w 0) domain).symm.trans (congrArg bit h.1)
    funext i
    have point : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := (by decide : ∀ i : Fin 4,i=0 ∨ i=1 ∨ i=2 ∨ i=3) i
    rcases point with rfl|rfl|rfl|rfl
    · exact first
    · exact congrArg Prod.fst h.2
    · exact congrArg (fun q => q.2.1) h.2
    · exact congrArg (fun q => q.2.2) h.2
  · intro h
    subst w
    constructor
    · cases a <;> cases b <;> decide
    · exact (kernel a b (a || b) (fresh a b 1) (fresh a b 2) (fresh a b 3)).mpr ⟨rfl,by cases a <;> cases b <;> rfl⟩

def canon (a b : Bool) : Fin 9 → Color :=
  word (bit a) (bit b) (bit (a || b)) (fresh a b 1) (fresh a b 2) (fresh a b 3)

def domainEdge (e : Edge) : Bool := decide (e.1.val<3 ∧ e.2.val<3) ||
  decide (e.1=2 ∧ 3≤e.2.val ∧ e.2.val<6)

theorem only_available : ∀ e : Edge,e.1.val<e.2.val → domainEdge e=false →
    (∀ a b,canon a b e.1≠canon a b e.2) → e∈edges := by
  have pairs : ∀ i j : Fin 9,i.val<j.val → domainEdge (i,j)=false →
      (∀ a b,canon a b i≠canon a b j) → (i,j)∈edges := by decide +kernel
  rintro ⟨i,j⟩
  exact pairs i j

theorem indispensable : ∀ i : Fin edges.length,
    ∃ (a b z : Bool) (x y t : Color),z≠(a || b) ∧
      respects (edges.erase (edges.get i)) (word (bit a) (bit b) (bit z) x y t) := by decide +kernel

theorem minimum (es : List Edge) (only : ∀ e∈es,e∈edges)
    (sound : ∀ (a b z : Bool) (x y t : Color),respects es (word (bit a) (bit b) (bit z) x y t) → z=(a || b)) :
    ∀ e∈edges,e∈es := by
  intro e member
  by_cases there : e∈es
  · exact there
  · exfalso
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
    obtain ⟨a,b,z,x,y,t,bad,passes⟩ := indispensable i
    apply bad
    apply sound a b z x y t
    intro f present
    have different : f≠edges.get i := fun same => there (same ▸ present)
    exact passes f ((List.mem_erase_of_ne different).mpr (only f present))

theorem fixed_word_minimum (es : List Edge) (ordered : ∀ e∈es,e.1.val<e.2.val)
    (excluded : ∀ e∈es,domainEdge e=false) (complete : ∀ a b,respects es (canon a b))
    (sound : ∀ (a b z : Bool) (x y t : Color),respects es (word (bit a) (bit b) (bit z) x y t) → z=(a || b)) :
    9≤es.length := by
  have all := minimum es (fun e h => only_available e (ordered e h) (excluded e h)
    (fun a b => complete a b e h)) sound
  exact List.Nodup.length_le_of_subset (by decide : edges.Nodup) all

end NPFormal.PaletteOR
