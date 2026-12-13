import TileFour
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

open NPFormal.FiniteRegions
variable {n : Nat}
def single (a : Fin n) : Mask n := fun i => i==a

theorem singleCount (a : Fin n) (c : Mask n) : count (single a) c=bit (c a) := by
  have eq : (fun i => if c i then bit (single a i) else 0)=
      (fun i => if i=a then bit (c a) else 0) := by
    funext i
    by_cases h : i=a
    · simp [single,h,bit]
    simp [single,h,bit]
  rw [count,eq]
  generalize he : List.finRange n=xs
  have nd : xs.Nodup := he ▸ List.nodup_finRange n
  have mem : a∈xs := he ▸ List.mem_finRange a
  clear he
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl|seen
    · have off : xs.map (fun j => if j=a then bit (c a) else 0)=xs.map (fun _ => 0) := by
        apply List.map_congr_left
        intro j h
        have ne : j≠a := fun u => (List.nodup_cons.mp nd).1 (u ▸ h)
        simp [ne]
      simp [off,List.map_const',List.sum_replicate_nat]
    · have ne : i≠a := fun u => (List.nodup_cons.mp nd).1 (u ▸ seen)
      simp [ne,ih (List.nodup_cons.mp nd).2 seen]

theorem addOne (w c : Mask n) (a : Fin n) (off : w a=false) :
    count (fun i => single a i || w i) c=bit (c a)+count w c := by
  rw [← singleCount a]
  unfold count
  change mass _ _=mass _ _+mass _ _
  rw [← mass_add]
  apply mass_congr
  intro i
  by_cases h : i=a <;> simp [h,single,off,bit]

theorem join (p : Fin n → W) (x y : W) (a : Fin n) (w : Mask n)
    (label : p a=x) (off : w a=false) (h : covers p y w) (t : W) (eq : square x y t O) :
    covers p t (fun i => single a i || w i) := by
  simp only [square,weighs,O,show bit false=0 from rfl,Nat.add_zero] at eq
  simp only [covers,addOne _ _ _ off,label,h.1,h.2.1,h.2.2,eq.1,eq.2.1,eq.2.2,and_self]

namespace Projection
variable (s : Projection n)

theorem noAll (only : ∀ t w,covers s.p t w → s.ok t w) : ¬∃ a,s.p a=A := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := s.needed
  have none : covers s.p O (fun _ => false) := by
    simp [covers,count,O,bit,List.map_const',List.sum_replicate_nat]
  have bc : b≠c := fun u => by subst c; rw [hb] at hc; contradiction
  have pair := join s.p B C b (single c) hb (by simp [single,bc])
    (by simp [covers,singleCount,hc]) BC (by simp [square,weighs,bit,B,C,BC,O])
  intro h
  · obtain ⟨a,ha⟩ := h
    have ab : a≠b := fun u => by subst b; rw [ha] at hb; contradiction
    have ac : a≠c := fun u => by subst c; rw [ha] at hc; contradiction
    apply (s.truth s.bad).mp _ rfl
    rcases s.order with e|e|e|e <;> rw [e]
    · exact ⟨_,only _ _ none⟩
    · exact ⟨single a,only _ _ (by simp [covers,singleCount,ha])⟩
    · exact ⟨_,only _ _ (join s.p A B a (single b) ha (by simp [single,ab])
        (by simp [covers,singleCount,hb]) AB (by simp [square,weighs,bit,A,B,AB,O]))⟩
    · exact ⟨_,only _ _ (join _ A BC a _ ha (by simp [single,ab,ac]) pair F
        (by simp [square,weighs,bit,A,BC,F,O]))⟩

/-- Three elements cannot attain exact counts even with an unbounded
supply of private rows. -/
theorem extra (uniq : s.unique) (only : ∀ t w,covers s.p t w → s.ok t w) : False := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := s.needed
  obtain ⟨_,⟨a,ha⟩,⟨d,hd⟩⟩ := s.missing (s.noAll only)
  have nd := s.fork ha hb hc hd
  simp at nd
  have first := join s.p AB C a (single c) ha (by simp [single,nd.1.2.1])
    (by simp [covers,singleCount,hc]) F (by simp [square,weighs,bit,AB,C,F,O])
  have other := join s.p B AC b (single d) hb (by simp [single,nd.2.1.2])
    (by simp [covers,singleCount,hd]) F (by simp [square,weighs,bit,B,AC,F,O])
  have clash := congrFun (uniq _ _ _ (only _ _ first) (only _ _ other)) a
  simp [single,nd.1.1,nd.1.2.2] at clash
end Projection

/-- An additional element can touch arbitrary helper rows and input
polarities. Each contact contributes the selected bit of one row. -/
inductive Contact (n : Nat) where
  | aux (i : Fin n)
  | left (b : Bool)
  | middle (b : Bool)
  | right (b : Bool)

def Contact.read (x : W) (w : Mask n) : Contact n → Bool
  | .aux i => w i
  | .left b => x.1==b
  | .middle b => x.2.1==b
  | .right b => x.2.2==b

def tally (xs : List (Contact n)) (x : W) (w : Mask n) :=
  mass xs (fun i => bit (i.read x w))

theorem complement (x y z u b : Bool) (h : weighs x y z u) :
    weighs (x==b) (y==b) (z==b) (u==b) := by
  cases b <;> cases x <;> cases y <;> cases z <;> cases u <;> simp [weighs,bit] at *

theorem affine (xs : List (Contact n)) : closed (n:=n) (fun x w => tally xs x w=1) := by
  intro x y z u a b c d first second third sq h
  have eq : tally xs x a+tally xs y b=tally xs z c+tally xs u d := by
    unfold tally
    rw [← mass_add,← mass_add]
    apply mass_congr
    intro i
    cases i with
    | aux j => exact h j
    | left k => exact complement _ _ _ _ k sq.1
    | middle k => exact complement _ _ _ _ k sq.2.1
    | right k => exact complement _ _ _ _ k sq.2.2
  omega

theorem addCount (col a b c d : Mask n) (h : ∀ i,weighs (a i) (b i) (c i) (d i)) :
    count a col+count b col=count c col+count d col := by
  unfold count
  change mass _ _+mass _ _=mass _ _+mass _ _
  rw [← mass_add,← mass_add]
  apply mass_congr
  intro i
  cases e : col i <;> simp [e]
  exact h i

def localLaw (p : Fin n → W) (more : List (List (Contact n))) (x : W) (w : Mask n) :=
  covers p x w ∧ ∀ t∈more,tally t x w=1

theorem localClosed (p : Fin n → W) (more : List (List (Contact n))) : closed (localLaw p more) := by
  intro x y z u a b c d first second third sq h
  have column (f : W → Bool) (g : weighs (f x) (f y) (f z) (f u))
      (s : count a (fun i => f (p i))=bit (f x))
      (t : count b (fun i => f (p i))=bit (f y))
      (r : count c (fun i => f (p i))=bit (f z)) :
      count d (fun i => f (p i))=bit (f u) := by
    have := addCount (fun i => f (p i)) _ _ _ _ h
    unfold weighs at g
    omega
  exact ⟨⟨column Prod.fst sq.1 first.1.1 second.1.1 third.1.1,
     column (fun v => v.2.1) sq.2.1 first.1.2.1 second.1.2.1 third.1.2.1,
     column (fun v => v.2.2) sq.2.2 first.1.2.2 second.1.2.2 third.1.2.2⟩,
     fun t h' => affine t _ _ _ _ _ _ _ _ (first.2 t h') (second.2 t h') (third.2 t h') sq h⟩

end CoverTiles
