import FiberClasses
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeFibers
open NPFormal

open FiniteRegions
variable {W : Type}

def test (rs : List (Row W)) (x : Nat) (w : W) := rs.all fun r => row r x w

/-- All four boundary labels include the reference. The two constant
words must have no extension and all other words must have one. -/
structure Projects (rs : List (Row W)) : Prop where
  zero : ∀ w,test rs 0 w=false
  ones : ∀ w,test rs 15 w=false
  yes : ∀ x : Nat,0<x → x<15 → ∃ w,test rs x w=true

def count (ws : List W) (rs : List (Row W)) (x : Nat) := card ws (test rs x)

theorem rowClass {rs : List (Row W)} (p : Projects rs) {r : Row W} (mem : r∈rs) :
    ∃ s : Shape,∀ w,response r w∈masks s := by
  apply inClass
  intro x pos small
  obtain ⟨w,ok⟩ := p.yes x pos small
  exact ⟨w,List.all_eq_true.mp ok r mem⟩

theorem omitted : ∀ s : Shape,∃ i : Fin 14,
    ∀ m∈masks s, m.testBit 0=false → m.testBit (i.val+1)=false := by decide

/-- At least two distinguishable private states are necessary. -/
theorem twoStates {rs : List (Row W)} (p : Projects rs) : ∃ w v : W,w≠v := by
  obtain ⟨w,_⟩ := p.yes 1 (by decide) (by decide)
  have no := p.zero w
  unfold test at no
  obtain ⟨r,m,fail⟩ := List.all_eq_false.mp no
  obtain ⟨s,h⟩ := rowClass p m
  obtain ⟨i,k⟩ := omitted s
  obtain ⟨v,hv⟩ := p.yes (i.val+1) (by omega) (by omega)
  refine ⟨w,v,?_⟩
  intro eq
  subst v
  have blocked := k _ (h w) ((responseBit r w (by decide)).trans (by simpa using fail))
  rw [responseBit r w (by omega),List.all_eq_true.mp hv r m] at blocked
  contradiction

theorem decisionBound {rs : List (Row W)} (p : Projects rs) : 2≤rs.length := by
  cases rs with
  | nil =>
    obtain ⟨w,_,_⟩ := twoStates p
    have := p.zero w
    contradiction
  | cons r rs =>
    cases rs with
    | cons => simp
    | nil =>
      obtain ⟨s,h⟩ := rowClass p (r:=r) (by simp)
      obtain ⟨i,k⟩ := omitted s
      obtain ⟨w,hw⟩ := p.yes (i.val+1) (by omega) (by omega)
      have bad := p.zero w
      simp only [test,List.all_cons,List.all_nil,Bool.and_true] at bad hw
      have blocked := k _ (h w) ((responseBit r w (by decide)).trans bad)
      rw [responseBit r w (by omega),hw] at blocked
      contradiction

def combined (a b c : Row W) (w : W) :=
  response a w &&& response b w &&& response c w

theorem combinedBit (a b c : Row W) (w : W) {x : Nat} (lt : x<16) :
    (combined a b c w).testBit x=test [a,b,c] x w := by
  simp only [combined,Nat.testBit_and,responseBit _ _ lt,test,List.all_cons,List.all_nil,
    Bool.and_true,Bool.and_assoc]

/-- Every realization with three rows has a specific additive identity.
It holds pointwise and so survives arbitrary private-state weights. -/
theorem relation {a b c : Row W} (p : Projects [a,b,c]) :
    ∃ i j k : Nat,(0<i ∧ i<15) ∧ (0<j ∧ j<15) ∧ (0<k ∧ k<15) ∧
      ∀ ws : List W,count ws [a,b,c] i+count ws [a,b,c] j=count ws [a,b,c] k := by
  obtain ⟨sa,ma⟩ := rowClass p (r:=a) (by simp)
  obtain ⟨sb,mb⟩ := rowClass p (r:=b) (by simp)
  obtain ⟨sc,mc⟩ := rowClass p (r:=c) (by simp)
  obtain ⟨⟨i,j,k⟩,ok,h⟩ := separate sa sb sc
  simp [valid] at ok
  obtain ⟨hi,hj,hk⟩ := ok
  refine ⟨i,j,k,hi,hj,hk,?_⟩
  intro ws
  unfold count
  rw [card_mass,card_mass,card_mass,← mass_add]
  apply mass_congr
  intro w
  have keep : live (combined a b c w)=true := by
    simp [live,combinedBit _ _ _ _ (by decide : 0<16),combinedBit _ _ _ _ (by decide : 15<16),
      p.zero w,p.ones w]
  have eq : hit (combined a b c w) i+hit (combined a b c w) j=hit (combined a b c w) k :=
    eq_of_beq (h _ (ma w) _ (mb w) _ (mc w) keep)
  simpa only [hit,combinedBit _ _ _ _ (Nat.lt_trans hi.2 (by decide : 15<16)),
    combinedBit _ _ _ _ (Nat.lt_trans hj.2 (by decide : 15<16)),
    combinedBit _ _ _ _ (Nat.lt_trans hk.2 (by decide : 15<16)),indicator] using eq

theorem uniformBound {rs : List (Row W)} (p : Projects rs) (ws : List W)
    (q : Nat) (pos : 0<q) (uniform : ∀ x : Nat,0<x → x<15 → count ws rs x=q) :
    4≤rs.length := by
  have lo := decisionBound p
  have three (a b c : Row W) (good : Projects [a,b,c])
      (same : ∀ x : Nat,0<x → x<15 → count ws [a,b,c] x=q) : False := by
    obtain ⟨i,j,k,hi,hj,hk,eq⟩ := relation good
    have h := eq ws
    rw [same _ hi.1 hi.2,same _ hj.1 hj.2,same _ hk.1 hk.2] at h
    omega
  match rs with
  | [] | [_] => simp at lo
  | [a,b] =>
    have eq (x : Nat) : test [a,b,b] x=test [a,b] x := by
      funext w
      simp [test]
    exfalso
    refine three a b b ⟨?_,?_,?_⟩ ?_
    · rw [eq]; exact p.zero
    · rw [eq]; exact p.ones
    · intro x l u; rw [eq]; exact p.yes x l u
    · intro x l u; unfold count; rw [eq]; exact uniform x l u
  | [a,b,c] => exact (three a b c p uniform).elim
  | _::_::_::_::_ => simp

end NaeFibers
