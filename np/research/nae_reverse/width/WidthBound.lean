import WidthDirection
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeWidth
open NPFormal FiniteRegions

variable {n : Nat} {W : Type}

def Mixed (x : Bits n) := ∃ i j,x i≠x j
def test (rs : List (Row n W)) (x : Bits n) (w : W) := rs.all (holds x w)

theorem fresh (xs : List (Fin n)) (small : xs.length<n) : ∃ i,i∉xs := by
  apply Classical.byContradiction
  intro no
  have sub : List.finRange n ⊆ xs := fun i _ => Classical.byContradiction (fun h => no ⟨i,h⟩)
  have := (List.nodup_finRange n).length_le_of_subset sub
  simp at this
  omega

theorem inhabited (ws : List W) (p : W → Bool) (pos : 0<card ws p) :
    ∃ w∈ws,p w=true := by
  simpa [card,List.length_pos_iff_exists_mem] using pos

theorem choosePair (wide : 4≤n) (rs : List (Row n W)) (ws : List W)
    (yes : ∀ y : Bits n,Mixed y → 0<card ws (test rs y))
    (no : ∀ w∈ws,test rs (fun _ => false) w=false)
    (x d : Bits n) (change : ∃ j,d j=true) (ok : ∀ r∈rs,freeze x r d) :
    ∃ i j, ∃ ne : i≠j, ∃ t p,Row.pair i j ne t p ∈ rs ∧ d i=true ∧ d j=true := by
  obtain ⟨j,dj⟩ := change
  obtain ⟨k,sep⟩ := fresh [j] (by simp; omega)
  simp at sep
  let y : Bits n := fun i => decide (i=j)
  obtain ⟨w,m,h⟩ := inhabited _ _ (yes y ⟨j,k,by simp [y,sep]⟩)
  obtain ⟨r,inR,fail⟩ := List.all_eq_false.mp (no w m)
  have pass := List.all_eq_true.mp h r inR
  have frozen := ok r inR
  have off (i : Fin n) (z : d i=false) : y i=false := by
    have ne : i≠j := fun e => by rw [e,dj] at z; contradiction
    simp [y,ne]
  cases r with
  | unary i p =>
    rw [holds,off i frozen] at pass
    exact (fail pass).elim
  | pair a b ne t p =>
    change d a=d b ∧ _ at frozen
    cases ha : d a with
    | false =>
      rw [holds,off a ha,off b (frozen.1.symm.trans ha)] at pass
      exact (fail pass).elim
    | true => exact ⟨a,b,ne,t,p,inR,ha,frozen.1.symm.trans ha⟩

def sameOutside (d a b : Bits n) := ∀ i,d i=false → a i=b i

def center (x d a : Bits n) : Bits n := fun i => if d i then x i else a i

theorem dominate {rs : List (Row n W)} (x d a : Bits n) (ok : ∀ r∈rs,freeze x r d)
    (y : Bits n) (outside : sameOutside d y a) (w : W) (pass : test rs y w=true) :
    test rs (center x d a) w=true := by
  apply List.all_eq_true.mpr
  intro r m
  have good := List.all_eq_true.mp pass r m
  have law := ok r m
  cases r with
  | unary i p =>
    simp only [holds,center,show d i=false from law,Bool.false_eq_true,ite_false]
    rw [← outside i law]
    exact good
  | pair i j _ t p =>
    simp only [freeze] at law
    cases h : d i with
    | true => simp [holds,center,h,law.1.symm.trans h,law.2 h]
    | false =>
      have g := law.1.symm.trans h
      simpa only [holds,center,h,g,Bool.false_eq_true,ite_false,outside i h,outside j g] using good

theorem reverse {ws : List W} (p q : W → Bool) (sub : ∀ w,p w=true → q w=true)
    (eq : card ws p=card ws q) : ∀ w∈ws,q w=true → p w=true := by
  rw [card_mass,card_mass] at eq
  have le (w : W) (_ : w∈ws) : indicator (p w)≤indicator (q w) := by
    cases h : p w
    · exact Nat.zero_le _
    · simp [indicator,sub w h]
  intro w m hot
  have := mass_equal _ _ _ le eq w m
  simpa [indicator,hot] using this

/-- All signed pairs affected by the same nonzero direction are free at
the center. A positive uniform fiber would let every central witness
serve all mixed boundary values in the subcube, even those falsifying
one of its incident pairs. -/
theorem minimum (wide : 4≤n) (rs : List (Row n W)) (ws : List W)
    (q : Nat) (pos : 0<q)
    (sound : ∀ x w,w∈ws → test rs x w=true → Mixed x)
    (uniform : ∀ x,Mixed x → card ws (test rs x)=q) :
    n≤rs.length := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨x,d,change,ok⟩ := direction rs small
  have yes (y : Bits n) (hy : Mixed y) : 0<card ws (test rs y) := by
    rw [uniform y hy]; exact pos
  have no (w : W) (m : w∈ws) : test rs (fun _ => false) w=false := by
    cases h : test rs (fun _ => false) w with
    | false => rfl
    | true =>
      obtain ⟨_,_,bad⟩ := sound _ _ m h
      exact (bad rfl).elim
  obtain ⟨i,j,ne,t,p,mem,di,dj⟩ := choosePair wide rs ws yes no x d change ok
  obtain ⟨a,ma⟩ := fresh [i,j] (by simp; omega)
  obtain ⟨b,mb⟩ := fresh [i,j,a] (by simp; omega)
  simp at ma mb
  let base : Bits n := fun k => decide (k=a)
  obtain ⟨w,inW,hit⟩ := inhabited _ _ (yes base ⟨a,b,by simp [base,mb]⟩)
  have passed := dominate x d base ok base (fun _ _ => rfl) w hit
  have mixed := sound _ w inW passed
  let bad : Bits n := fun k => if k=i then p w else if k=j then p w ^^ t else base k
  have diff : Mixed bad := ⟨a,b,by simp [bad,base,ma,mb]⟩
  have outside : sameOutside d bad base := by
    intro k hk
    have ki : k≠i := fun h => by rw [h,di] at hk; contradiction
    have kj : k≠j := fun h => by rw [h,dj] at hk; contradiction
    simp [bad,ki,kj]
  have equal := (uniform bad diff).trans (uniform _ mixed).symm
  have rejected := reverse _ _ (dominate x d base ok bad outside) equal w inW passed
  have fail := List.all_eq_true.mp rejected _ mem
  cases hp : p w <;> cases t <;> simp [holds,bad,ne.symm,hp] at fail

end NaeWidth
