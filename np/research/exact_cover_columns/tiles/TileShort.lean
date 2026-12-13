import TileElements
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

open NPFormal.FiniteRegions
variable {n : Nat}
def tests (ts : List (List (Contact n))) (x : W) (w : Mask n) :=
  ∀ c∈ts,tally c x w=1

def even4 (a b c d : Bool) := d=((a^^b)^^c)

theorem parity : ∀ a b c d u v x y : Bool, even4 a b c d → even4 u v x y →
    bit a+bit u=1 → bit b+bit v=1 → bit c+bit x=1 → bit d+bit y=1 := by
  unfold even4
  decide +kernel

theorem flip (a b c : Mask n) (i : Contact n) :
    even4 (i.read A a) (i.read B b) (i.read AB c) (i.read O (fun j => (a j^^b j)^^c j)) := by
  cases i with
  | aux j => rfl
  | left v | middle v | right v => cases v <;> rfl

theorem binaryLower (cs : List (List (Contact n)))
    (law : ∀ x y,(∃ w,tests cs (x,y,false) w) ↔ (x || y)=true) :
    1≤n ∧ 1≤cs.length ∧ 3≤mass cs List.length := by
  obtain ⟨a,ha⟩ := (law true false).mpr rfl
  obtain ⟨b,hb⟩ := (law false true).mpr rfl
  obtain ⟨c,hc⟩ := (law true true).mpr rfl
  have no (w : Mask n) : ¬tests cs O w := fun ok => by
    have := (law false false).mp ⟨w,ok⟩; contradiction
  have rows : 1≤n := by
    by_cases h : 1≤n
    · exact h
    exfalso
    refine no a (fun i m => affine i A B AB O a b c a (ha i m) (hb i m) (hc i m)
      (by simp [square,A,B,AB,O,weighs,bit]) ?_)
    intro j
    have := j.isLt
    omega
  have big : ∃ t∈cs,3≤t.length := by
    apply Classical.byContradiction
    intro small
    apply no (fun j => (a j^^b j)^^c j)
    intro t ht
    have bound : t.length<3 := Nat.lt_of_not_ge (fun e => small ⟨_,ht,e⟩)
    have one := ha t ht
    have two := hb t ht
    have three := hc t ht
    match t with
    | [] => contradiction
    | [i] =>
      simpa [tally,mass,show bit false=0 from rfl] using parity _ _ _ _ false false false false (flip a b c i) rfl one two three
    | [i,j] =>
      simpa [tally,mass] using parity _ _ _ _ _ _ _ _ (flip a b c i) (flip a b c j) one two three
    | _::_::_::_ => simp at bound; omega
  obtain ⟨t,mem,size⟩ := big
  refine ⟨rows,List.length_pos_of_mem mem,?_⟩
  have le (xs : List (List (Contact n))) (m : t∈xs) : t.length≤mass xs List.length := by
    induction xs with
    | nil => contradiction
    | cons i xs ih =>
      change t.length≤i.length+mass xs List.length
      rcases List.mem_cons.mp m with rfl|seen
      · omega
      have := ih seen
      omega
  exact Nat.le_trans size (le cs mem)

theorem unitLower (cs : List (List (Contact n)))
    (law : ∀ x,(∃ w,tests cs (x,false,false) w) ↔ x=true) :
    1≤cs.length ∧ 1≤mass cs List.length := by
  obtain ⟨a,h⟩ := (law true).mpr rfl
  cases cs with
  | nil =>
    have := (law false).mp ⟨a,by simp [tests]⟩
    contradiction
  | cons i xs =>
    have hi := h i (by simp)
    cases i with
    | nil => contradiction
    | cons j ys =>
      change 1≤xs.length+1 ∧ 1≤(ys.length+1)+mass xs List.length
      omega

theorem binaryStrict (cs : List (List (Contact n)))
    (law : ∀ x y,(∃ w,tests cs (x,y,false) w) ↔ (x || y)=true)
    (many : ∀ t∈[A,B,AB],∃ a b,tests cs t a ∧ tests cs t b ∧ a≠b) : 2≤n := by
  have := (binaryLower _ law).1
  by_cases h : 2≤n
  · exact h
  have zero (t : W) (m : t∈[A,B,AB]) : tests cs t (fun _ => false) := by
    obtain ⟨a,b,ha,hb,ne⟩ := many t m
    by_cases x : a ⟨0,by omega⟩=false
    · have eq : a=(fun _ => false) := by
        funext i; exact (congrArg a (show i=⟨0,by omega⟩ from Fin.ext (by omega))).trans x
      exact eq ▸ ha
    have eq : b=(fun _ => false) := by
      funext i
      cases y : b i
      · rfl
      exfalso
      apply ne
      funext j
      have z : a ⟨0,by omega⟩=true := by simpa using x
      exact ((congrArg a (show j=⟨0,by omega⟩ from Fin.ext (by omega))).trans z).trans
        ((congrArg b (show j=i from Fin.ext (by omega))).trans y).symm
    exact eq ▸ hb
  have bad : tests cs O (fun _ => false) := fun i m =>
    affine i _ _ _ _ _ _ _ _ (zero A (by simp) i m) (zero B (by simp) i m)
      (zero AB (by simp) i m) (by simp [square,weighs,A,B,AB,O,bit]) (fun _ => rfl)
  have := (law false false).mp ⟨_,bad⟩
  contradiction

end CoverTiles
