import NPFormal.FiniteRegions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeFibers
open NPFormal

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

abbrev Shape := Fin 16
abbrev Equation := Nat × Nat × Nat

/-- Bit w is the response on the four-bit boundary word w. Four unary
families, then two possible relative signs per unordered pair of ports. -/
def masks (s : Shape) : List Nat :=
  match s.val with
  | 0 => [0,65535,43690,21845]
  | 1 => [0,65535,52428,13107]
  | 2 => [0,65535,61680,3855]
  | 3 => [0,65535,65280,255]
  | 4 => [0,61166,30583]
  | 5 => [0,48059,56797]
  | 6 => [0,64250,24415]
  | 7 => [0,44975,62965]
  | 8 => [0,65450,22015]
  | 9 => [0,43775,65365]
  | 10 => [0,64764,16191]
  | 11 => [0,53199,62451]
  | 12 => [0,65484,13311]
  | 13 => [0,52479,65331]
  | 14 => [0,65520,4095]
  | _ => [0,61695,65295]

/-- Short certificates found by search. The checker verifies the equation
for every permitted response of each of the three rows. -/
def keys : List Equation :=
  [(1,1,1),(2,2,2),(7,7,7),(4,4,4),(3,3,3),(1,7,3),
   (1,11,3),(1,13,5),(2,7,3),(4,7,5),(2,11,3),(1,2,3),
   (2,4,6),(1,4,5),(1,7,5),(1,14,6),(2,8,5),(1,14,5),
   (1,8,6),(4,8,3),(1,14,3),(2,7,6),(1,12,4),(1,12,5),
   (2,9,1),(1,10,2),(1,10,3),(2,5,1),(1,6,2),(1,6,3),
   (3,12,1),(3,12,2),(3,12,4),(1,11,9),(1,13,9),(3,12,7)]

def valid (e : Equation) : Bool :=
  [e.1,e.2.1,e.2.2].all fun i => 0<i && i<15

def hit (m i : Nat) : Nat := if m.testBit i then 1 else 0
def balances (e : Equation) (m : Nat) : Bool :=
  hit m e.1 + hit m e.2.1 == hit m e.2.2
def live (m : Nat) : Bool := !(m.testBit 0 || m.testBit 15)

def patterns (a b c : Shape) : List Nat :=
  (masks a).flatMap fun x => (masks b).flatMap fun y =>
    (masks c).filterMap fun z =>
      let m := x &&& y &&& z
      if live m then some m else none

def check (a b c : Shape) :=
  keys.any fun e => (patterns a b c).all (balances e)

def slice (a : Shape) := (List.finRange 16).all fun b =>
  decide (b<a) || (List.finRange 16).all fun c => decide (c<b) || check a b c

theorem keyRange : keys.all valid = true := by decide

private theorem slice0 : slice 0=true := by decide
private theorem slice1 : slice 1=true := by decide
private theorem slice2 : slice 2=true := by decide
private theorem slice3 : slice 3=true := by decide
private theorem slice4 : slice 4=true := by decide
private theorem slice5 : slice 5=true := by decide
private theorem slice6 : slice 6=true := by decide
private theorem slice7 : slice 7=true := by decide
private theorem slice8 : slice 8=true := by decide
private theorem slice9 : slice 9=true := by decide
private theorem slice10 : slice 10=true := by decide
private theorem slice11 : slice 11=true := by decide
private theorem slice12 : slice 12=true := by decide
private theorem slice13 : slice 13=true := by decide
private theorem slice14 : slice 14=true := by decide
private theorem slice15 : slice 15=true := by decide

theorem checked (a : Shape) : slice a=true := by
  have h : (List.finRange 16).all slice=true := by
    rw [show List.finRange 16=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
    simp only [List.all_cons,List.all_nil,slice0,slice1,slice2,slice3,slice4,slice5,slice6,slice7,slice8,slice9,slice10,slice11,slice12,slice13,slice14,slice15,Bool.and_true]
  exact List.all_eq_true.mp h a (List.mem_finRange a)

def Separates (a b c : Shape) := ∃ e : Equation,valid e=true ∧
  ∀ x∈masks a, ∀ y∈masks b, ∀ z∈masks c, live (x &&& y &&& z)=true →
    balances e (x &&& y &&& z)=true

theorem sorted {a b c : Shape} (ab : a≤b) (bc : b≤c) : Separates a b c := by
  have t := List.all_eq_true.mp (checked a) b (List.mem_finRange _)
  have f : ¬b<a := Nat.not_lt.mpr ab
  simp only [f,decide_false,Bool.false_or] at t
  have h := List.all_eq_true.mp t c (List.mem_finRange _)
  have g : ¬c<b := Nat.not_lt.mpr bc
  simp only [g,decide_false,Bool.false_or,check] at h
  obtain ⟨e,member,law⟩ := List.any_eq_true.mp h
  refine ⟨e,List.all_eq_true.mp keyRange e member,?_⟩
  intro x mx y my z mz ok
  apply List.all_eq_true.mp law
  exact List.mem_flatMap.mpr ⟨_,mx,List.mem_flatMap.mpr ⟨_,my,
    List.mem_filterMap.mpr ⟨_,mz,by simp [ok]⟩⟩⟩

theorem swap12 {a b c : Shape} (h : Separates a b c) : Separates b a c := by
  obtain ⟨e,v,l⟩ := h
  refine ⟨e,v,?_⟩
  intro x mx y my z mz
  rw [Nat.and_comm x y]
  exact l y my x mx z mz

theorem swap23 {a b c : Shape} (h : Separates a b c) : Separates a c b := by
  obtain ⟨e,v,l⟩ := h
  refine ⟨e,v,?_⟩
  intro x mx y my z mz
  rw [Nat.and_assoc,Nat.and_comm y z,← Nat.and_assoc]
  exact l x mx z mz y my

theorem separate (a b c : Shape) : Separates a b c := by
  rcases Nat.le_total a.val b.val with x|x
  · rcases Nat.le_total b.val c.val with y|y
    · exact sorted x y
    rcases Nat.le_total a.val c.val with z|z
    · exact swap23 (sorted z y)
    exact swap23 (swap12 (sorted z x))
  rcases Nat.le_total a.val c.val with y|y
  · exact swap12 (sorted x y)
  rcases Nat.le_total b.val c.val with z|z
  · exact swap12 (swap23 (sorted z y))
  exact swap12 (swap23 (swap12 (sorted z x)))

end NaeFibers
