import NPFormal.ExactCover.IndexedExactCover
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverTiles

/-- Residual demand on three distinguished elements after the input
rows have been chosen. Reorder ports so that only 100 can be a
forbidden singleton. -/
abbrev W := Bool × Bool × Bool
abbrev O : W := (false,false,false)
abbrev A : W := (true,false,false)
abbrev B : W := (false,true,false)
abbrev C : W := (false,false,true)
abbrev AB : W := (true,true,false)
abbrev AC : W := (true,false,true)
abbrev BC : W := (false,true,true)
abbrev F : W := (true,true,true)
abbrev Mask (n : Nat) := Fin n → Bool

variable {n : Nat}
def bit (b : Bool) : Nat := if b then 1 else 0
def weighs (i j k l : Bool) := bit i+bit j=bit k+bit l
def square (i j k l : W) :=
  weighs i.1 j.1 k.1 l.1 ∧ weighs i.2.1 j.2.1 k.2.1 l.2.1 ∧ weighs i.2.2 j.2.2 k.2.2 l.2.2

def count (w : Mask n) (c : Mask n) :=
  ((List.finRange n).map (fun i => if c i then bit (w i) else 0)).sum

def covers (p : Fin n → W) (x : W) (w : Mask n) :=
  count w (fun i => (p i).1)=bit x.1 ∧
  count w (fun i => (p i).2.1)=bit x.2.1 ∧
  count w (fun i => (p i).2.2)=bit x.2.2

/-- All additional exact-cover columns obey this closure, even those
with arbitrary contacts on both polarities of the input rows. -/
def closed (ok : W → Mask n → Prop) :=
  ∀ x y z u a b c d,ok x a → ok y b → ok z c → square x y z u →
    (∀ i,weighs (a i) (b i) (c i) (d i)) → ok u d

structure Projection (n : Nat) where
  bad : W
  order : bad=O ∨ bad=A ∨ bad=AB ∨ bad=F
  p : Fin n → W
  split : ∀ g∈([Prod.fst, fun t : W => t.2.1, fun t : W => t.2.2] : List (W → Bool)),
    ∃ i j,i≠j ∧ g (p i)=true ∧ g (p j)=true
  ok : W → Mask n → Prop
  marks : ∀ x w,ok x w → covers p x w
  truth : ∀ x,(∃ w,ok x w) ↔ x≠bad
  linear : closed ok

theorem countWitness (w c : Mask n) (h : count w c=1) :
    ∃ i,c i=true ∧ w i=true := by
  apply Classical.byContradiction
  intro impossible
  have zero : ∀ i,c i=true → w i=false := by
    intro i a
    cases b : w i
    · rfl
    · exact (impossible ⟨i,a,b⟩).elim
  have e : (fun i => if c i then bit (w i) else 0)=(fun _ : Fin n => 0) := by
    funext i
    cases a : c i <;> simp [bit,zero i,a]
  simp [count,e,List.map_const',List.sum_replicate_nat] at h

theorem countZero (w c : Mask n) (h : count w c=0) (i : Fin n) (a : w i=true) :
    c i=false := by
  unfold count at h
  have le (xs : List (Fin n)) (mem : i∈xs) :
      (if c i then bit (w i) else 0)≤(xs.map (fun j => if c j then bit (w j) else 0)).sum := by
    induction xs with
    | nil => contradiction
    | cons j xs ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with rfl|u
      · omega
      · have := ih u
        omega
  have bound := le _ (List.mem_finRange i)
  rw [h] at bound
  cases eq : c i
  · rfl
  · simp [eq,a,bit,h] at bound

namespace Projection
variable (s : Projection n)

theorem live (x : W) (h : x≠s.bad) : ∃ w,covers s.p x w := by
  obtain ⟨w,ok⟩ := (s.truth x).mpr h
  exact ⟨w,s.marks x w ok⟩

theorem needed : (∃ i,s.p i=B) ∧ (∃ i,s.p i=C) := by
  obtain ⟨w,a,b,c⟩ := s.live B (by rcases s.order with h|h|h|h <;> rw [h] <;> decide)
  obtain ⟨i,d,e⟩ := countWitness _ _ b
  obtain ⟨v,x,y,z⟩ := s.live C (by rcases s.order with h|h|h|h <;> rw [h] <;> decide)
  obtain ⟨j,f,g⟩ := countWitness _ _ z
  exact ⟨⟨i,Prod.ext (countZero _ _ a i e) (Prod.ext d (countZero _ _ c i e))⟩,
    ⟨j,Prod.ext (countZero _ _ x j g) (Prod.ext (countZero _ _ y j g) f)⟩⟩

theorem missing (h : ¬∃ i,s.p i=A) : s.bad=A ∧ (∃ i,s.p i=AB) ∧ (∃ i,s.p i=AC) := by
  have eq : s.bad=A := by
    apply Classical.byContradiction
    intro diff
    obtain ⟨w,a,b,c⟩ := s.live A (Ne.symm diff)
    obtain ⟨i,d,e⟩ := countWitness _ _ a
    exact h ⟨i,Prod.ext d (Prod.ext (countZero _ _ b i e) (countZero _ _ c i e))⟩
  obtain ⟨w,a,_,c⟩ := s.live AB (by rw [eq]; decide)
  obtain ⟨i,d,e⟩ := countWitness _ _ a
  obtain ⟨v,x,y,_⟩ := s.live AC (by rw [eq]; decide)
  obtain ⟨j,f,g⟩ := countWitness _ _ x
  have bi : (s.p i).2.1=true := by
    cases q : (s.p i).2.1
    · exact (h ⟨i,Prod.ext d (Prod.ext q (countZero _ _ c i e))⟩).elim
    · rfl
  have cj : (s.p j).2.2=true := by
    cases q : (s.p j).2.2
    · exact (h ⟨j,Prod.ext f (Prod.ext (countZero _ _ y j g) q)⟩).elim
    · rfl
  exact ⟨eq,⟨i,Prod.ext d (Prod.ext bi (countZero _ _ c i e))⟩,
    ⟨j,Prod.ext f (Prod.ext (countZero _ _ y j g) cj)⟩⟩
end Projection
end CoverTiles
