import CompactRows
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace MatchingChoices
open NPFormal NPFormal.ExactOneMatching
open NPFormal.MatchingPorts (Axis Perfect)
open NPFormal.PermutationMatrix (ExactlyOne)
open NPFormal.MatchingOccurrenceCycle (next previous)

variable (p : Input) (d : Mode)

def send (f : Palette p) : Axis → Occ p → Occ p
  | .x,i => occurrence (clauseOf i) (f i)
  | .y,i => i
  | .z,i => if value p i (f i) then i else next (owner p) i

def Full {A : Type} [DecidableEq A] (f : A → A) : Prop :=
  ∀ j, ExactlyOne (fun i => decide (f i = j))

theorem at_core (f : Palette p) (b : Extras p d) (a : Axis) (j : Occ p) :
    ExactlyOne (fun i => decide (send p f a i = j)) ↔
      ExactlyOne (fun r => decide (dest p d a r = .inl j) && paint p d f b r) := by
  apply one_along (fun i => Sum.inl (i,f i))
  · intro i
    apply Bool.eq_iff_iff.mpr
    cases a <;> simp [dest,paint,send] <;> exact ⟨of_decide_eq_true,decide_eq_true⟩
  · intro i k eq
    exact (Prod.mk.inj (Sum.inl.inj eq)).1
  · rintro (⟨i,x⟩ | ⟨g,r⟩) hit
    · have eq : f i = x := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2
      exact ⟨i,by rw [eq]⟩
    · cases a <;> simp [dest] at hit

theorem hits_iff (f : Palette p) (b : Extras p d) :
    Hits p d (paint p d f b) ↔ ∀ a, Full (send p f a) := by
  constructor
  · exact fun h a j => (at_core p d f b a j).mpr (h a _)
  · rintro h a (i | ⟨g,r⟩)
    · exact (at_core p d f b a i).mp (h a i)
    · apply (on_private p d _ g).mpr _ a r
      exact (MatchingBinaryMinimum.binary_port_models _).mpr ⟨b g,rfl⟩

def localWord (f : Palette p) (c : Cl p) : Word :=
  (f (occurrence c 0),f (occurrence c 1),f (occurrence c 2))

theorem full_three (f : Color → Color) : Full f ↔ perm (f 0,f 1,f 2) := by
  have check : ∀ a b c : Color, (∀ j : Color, TripleBridge.truth true
      (decide (a=j)) (decide (b=j)) (decide (c=j)) = true) ↔ perm (a,b,c) := by decide
  unfold Full
  simp only [triple_exact]
  exact check ..

theorem x_iff (f : Palette p) : Full (send p f .x) ↔ ∀ c, perm (localWord p f c) := by
  have part (c : Cl p) (x : Color) :
      ExactlyOne (fun j => decide (f (occurrence c j) = x)) ↔
        ExactlyOne (fun i => decide (send p f .x i = occurrence c x)) := by
    apply one_along (occurrence c)
    · intro j
      simp only [send,clause_occurrence]
      have inj (a b : Color) : occurrence c a = occurrence c b ↔ a=b := by
        constructor
        · intro eq
          simpa using congrArg (positionInClause (p:=p)) eq
        · exact congrArg _
      simp [inj]
    · intro i j h
      simpa using congrArg (positionInClause (p:=p)) h
    · intro i hit
      have eq := congrArg (clauseOf (p:=p)) (of_decide_eq_true hit)
      simp [send] at eq
      exact ⟨positionInClause i,by rw [← eq,occurrence_split]⟩
  constructor
  · intro all c
    exact (full_three (fun j => f (occurrence c j))).mp (fun x => (part c x).mpr (all _))
  · intro ok i
    have h := (full_three (fun j => f (occurrence (clauseOf i) j))).mpr (ok _)
    have one := (part (clauseOf i) (positionInClause i)).mp (h _)
    rw [occurrence_split] at one
    exact one

def consistent (f : Palette p) : Prop :=
  ∀ i, value p (next (owner p) i) (f (next (owner p) i)) = value p i (f i)

theorem z_iff (f : Palette p) : Full (send p f .z) ↔ consistent p f := by
  let val (i : Occ p) := value p i (f i)
  let nx := next (owner p)
  let prev := previous (owner p)
  have fwd (i) : prev (nx i) = i := MatchingOccurrenceCycle.previous_next ..
  have rev (i) : nx (prev i) = i := MatchingOccurrenceCycle.next_previous ..
  have shape (i) : send p f .z i = if val i then i else nx i := rfl
  change Full _ ↔ ∀ i, val (nx i) = val i
  constructor
  · intro ok i
    obtain ⟨⟨j,hj⟩,one⟩ := ok (nx i)
    cases ei : val i <;> cases en : val (nx i)
    · rfl
    · have eq := one i (nx i) (by simp [shape,ei]) (by simp [shape,en])
      rw [← eq] at en
      exact en.symm.trans ei
    · have eq := of_decide_eq_true hj
      rw [shape] at eq
      split at eq
      · rename_i h
        rw [eq] at h
        exact en.symm.trans h
      · have ji : j = i := by simpa only [fwd] using congrArg prev eq
        subst j
        contradiction
    · rfl
  · intro agree j
    let inverse (i : Occ p) := if val i then i else prev i
    have right : send p f .z (inverse j) = j := by
      have back := agree (prev j)
      rw [rev] at back
      cases h : val j <;> simp [inverse,shape,h,← back,rev]
    have left (i) : inverse (send p f .z i) = i := by
      cases h : val i <;> simp [inverse,shape,h,agree,fwd]
    refine ⟨⟨inverse j,decide_eq_true right⟩,?_⟩
    intro i k hi hk
    have eq := (of_decide_eq_true hi).trans (of_decide_eq_true hk).symm
    simpa only [left] using congrArg inverse eq

theorem full_id {A : Type} [DecidableEq A] : Full (fun i : A => i) :=
  fun i => ⟨⟨i,by simp⟩,fun _ _ h g => (of_decide_eq_true h).trans (of_decide_eq_true g).symm⟩

theorem axes (f : Palette p) (b : Extras p d) :
    Hits p d (paint p d f b) ↔ (∀ c, perm (localWord p f c)) ∧ consistent p f := by
  rw [hits_iff,← x_iff,← z_iff]
  constructor
  · exact fun h => ⟨h .x,h .z⟩
  · rintro ⟨a,b⟩ (_|_|_)
    · exact a
    · exact full_id
    · exact b

end MatchingChoices
