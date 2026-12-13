import WidthBound
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeWidth
open NPFormal FiniteRegions

variable {n : Nat} {W : Type}

inductive Atom (n : Nat) (W : Type)
  | port (i : Fin n) (neg : Bool)
  | hidden (p : W → Bool)

abbrev Triple (n : Nat) (W : Type) := Atom n W × Atom n W × Atom n W

def value (x : Bits n) (w : W) : Atom n W → Bool
  | .port i t => x i ^^ t
  | .hidden p => p w

def nae (a b c : Bool) := (a != b) || (a != c)
def eval (x : Bits n) (w : W) (r : Triple n W) :=
  nae (value x w r.1) (value x w r.2.1) (value x w r.2.2)

def edge (i j : Fin n) (s t : Bool) (p : W → Bool) : Row n W :=
  if ne : i=j then .unary i (fun v w => nae (v ^^ s) (v ^^ t) (p w))
  else .pair i j ne (s ^^ t) (fun w => p w ^^ s)

theorem edgeLaw (x : Bits n) (w : W) (i j : Fin n) (s t : Bool) (p : W → Bool) :
    holds x w (edge i j s t p)=nae (x i ^^ s) (x j ^^ t) (p w) := by
  unfold edge
  split
  · next eq => subst j; rfl
  · simp only [holds]
    cases s <;> cases t <;> cases x i <;> cases x j <;> cases p w <;> rfl

/-- At least four ports ensure every port-only row in a valid projection
is a tautology. This includes repeated and complementary occurrences. -/
theorem fill (wide : 4≤n) (x : Bits n) (i j k : Fin n) :
    ∃ y : Bits n,Mixed y ∧ y i=x i ∧ y j=x j ∧ y k=x k := by
  obtain ⟨z,freshZ⟩ := fresh [i,j,k] (by simp; omega)
  simp at freshZ
  let y : Bits n := fun a => if a=z then !(x i) else x a
  refine ⟨y,⟨z,i,?_⟩,?_,?_,?_⟩ <;>
    simp [y,Ne.symm freshZ.1,Ne.symm freshZ.2.1,Ne.symm freshZ.2.2]

def lower (base : Fin n) : Triple n W → Row n W
  | (.port ..,.port ..,.port ..) => .unary base (fun _ _ => true)
  | (.port i s,.port j t,.hidden f) => edge i j s t f
  | (.port i s,.hidden f,.port j t) => edge i j s t f
  | (.hidden f,.port i s,.port j t) => edge i j s t f
  | (.port i t,.hidden f,.hidden g) => .unary i (fun v w => nae (v ^^ t) (f w) (g w))
  | (.hidden f,.port i t,.hidden g) => .unary i (fun v w => nae (f w) (v ^^ t) (g w))
  | (.hidden f,.hidden g,.port i t) => .unary i (fun v w => nae (f w) (g w) (v ^^ t))
  | (.hidden f,.hidden g,.hidden p) => .unary base (fun _ w => nae (f w) (g w) (p w))

theorem lowerLaw (wide : 4≤n) (base : Fin n) (r : Triple n W)
    (live : ∀ y : Bits n,Mixed y → ∃ w,eval y w r=true) (x : Bits n) (w : W) :
    holds x w (lower base r) = eval x w r := by
  have swap (a b c : Bool) : nae a b c=nae a c b := by cases a <;> cases b <;> cases c <;> rfl
  have rotate (a b c : Bool) : nae a b c=nae c a b := by cases a <;> cases b <;> cases c <;> rfl
  obtain ⟨a,b,c⟩ := r
  cases a <;> cases b <;> cases c <;> first | rfl | skip
  · next i s j t k u =>
    obtain ⟨y,h,hi,hj,hk⟩ := fill wide x i j k
    obtain ⟨v,hv⟩ := live y h
    simpa [lower,holds,eval,value,hi,hj,hk] using hv
  · exact edgeLaw _ _ _ _ _ _ _
  · simp only [lower,eval,value,edgeLaw]; exact swap _ _ _
  · simp only [lower,eval,value,edgeLaw]; exact rotate _ _ _

def accepts (rs : List (Triple n W)) (x : Bits n) (w : W) :=
  rs.all (eval x w)

theorem arbitrarySignals (wide : 4≤n) (rs : List (Triple n W)) (ws : List W)
    (q : Nat) (pos : 0<q)
    (sound : ∀ x w,w∈ws → accepts rs x w=true → Mixed x)
    (uniform : ∀ x,Mixed x → card ws (accepts rs x)=q) : n≤rs.length := by
  let base : Fin n := ⟨0,by omega⟩
  have allRows (r : Triple n W) (m : r∈rs) (y : Bits n) (hy : Mixed y) :
      ∃ w,eval y w r=true := by
    obtain ⟨w,_,h⟩ := inhabited _ _ (show 0<card ws (accepts rs y) by rw [uniform y hy]; exact pos)
    exact ⟨w,List.all_eq_true.mp h r m⟩
  have eq (x : Bits n) : test (rs.map (lower base)) x=accepts rs x := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [test,accepts,List.all_map,List.all_eq_true,Function.comp_def]
    constructor
    · intro h r m
      rw [← lowerLaw wide base r (allRows r m)]
      exact h r m
    · intro h r m
      rw [lowerLaw wide base r (allRows r m)]
      exact h r m
  rw [← List.length_map (f:=lower (W:=W) base) (as:=rs)]
  apply minimum wide _ ws q pos
  · intro x w m
    rw [eq]
    exact sound x w m
  · intro x h
    rw [eq,uniform x h]

end NaeWidth
