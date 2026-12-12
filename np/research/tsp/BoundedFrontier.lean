import WalkComponents
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BoundedFrontier
open WalkComponents (Adj Connected)
open FiniteRegions (card)

def step {n : Nat} (adj : Adj n) (root : Fin n) (old : Fin n → Bool) (u : Fin n) : Bool :=
  if u=root then true else
    old u || (List.finRange n).any (fun v => (u != v) && (adj u v && old v))

def rounds {n : Nat} (adj : Adj n) (root : Fin n) : Nat → Fin n → Bool
  | 0 => fun u => u==root
  | k+1 => step adj root (rounds adj root k)

theorem root_reached {n : Nat} (adj : Adj n) (root : Fin n) (k : Nat) :
    rounds adj root k root=true := by
  cases k <;> simp [rounds,step]

theorem step_keeps {n : Nat} (adj : Adj n) (root : Fin n) (old : Fin n → Bool) (u : Fin n)
    (seen : old u=true) : step adj root old u=true := by
  by_cases same : u=root <;> simp [step,same,seen]

theorem step_adds {n : Nat} (adj : Adj n) (root : Fin n) (old : Fin n → Bool)
    {u v : Fin n} (edge : adj u v=true) (seen : old v=true) : step adj root old u=true := by
  by_cases same : u=v
  · exact step_keeps adj root old u (same.symm ▸ seen)
  by_cases rootHit : u=root
  · simp [step,rootHit]
  · simp only [step,ite_eq_right rootHit,Bool.or_eq_true,List.any_eq_true]
    exact Or.inr ⟨v,List.mem_finRange v,by simp [same,edge,seen]⟩

theorem sound {n : Nat} (adj : Adj n) (symmetric : ∀ a b,adj a b=adj b a) (root : Fin n) (k : Nat)
    (u : Fin n) (seen : rounds adj root k u=true) : Connected adj root u := by
  induction k generalizing u with
  | zero =>
    have same : u=root := beq_iff_eq.mp seen
    subst u
    exact .self _
  | succ k ih =>
    by_cases same : u=root
    · subst u
      exact .self _
    simp only [rounds,step,ite_eq_right same,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at seen
    rcases seen with old | ⟨v,_,_,edge,prior⟩
    · exact ih u old
    · exact .join (ih v prior) (.edge ((symmetric v u).trans edge))

theorem boundary {n : Nat} {adj : Adj n} {u v : Fin n} (path : Connected adj u v)
    (old : Fin n → Bool) (seen : old u=true) (missed : old v=false) :
    ∃ a b, old a=true ∧ old b=false ∧ adj a b=true := by
  induction path with
  | self _ => rw [seen] at missed; cases missed
  | edge edge => exact ⟨_,_,seen,missed,edge⟩
  | @join _ middle _ _ _ first last =>
    cases h : old middle
    · exact first seen h
    · exact last h missed

theorem card_mono {A : Type} (xs : List A) (p q : A → Bool)
    (keeps : ∀ x∈xs,p x=true → q x=true) : card xs p≤card xs q := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have tail := ih (fun x mem => keeps x (List.mem_cons_of_mem _ mem))
    cases hp : p a
    · cases hq : q a <;> simp [card,hp,hq] at tail ⊢ <;> omega
    · have hq := keeps a (List.mem_cons_self ..) hp
      simp [card,hp,hq] at tail ⊢
      omega

theorem card_grows {A : Type} (xs : List A) (p q : A → Bool)
    (keeps : ∀ x∈xs,p x=true → q x=true) (w : A) (member : w∈xs)
    (old : p w=false) (new : q w=true) : card xs p<card xs q := by
  induction xs with
  | nil => cases member
  | cons a xs ih =>
    have keepsTail : ∀ x∈xs,p x=true → q x=true := fun x mem => keeps x (List.mem_cons_of_mem _ mem)
    rcases List.mem_cons.mp member with same | tail
    · subst w
      have lower := card_mono xs p q keepsTail
      simp [card,old,new] at lower ⊢
      omega
    · have lower := ih keepsTail tail
      cases hp : p a
      · cases hq : q a <;> simp [card,hp,hq] at lower ⊢ <;> omega
      · have hq := keeps a (List.mem_cons_self ..) hp
        simp [card,hp,hq] at lower ⊢
        omega

theorem grows {n : Nat} (adj : Adj n) (symmetric : ∀ a b,adj a b=adj b a)
    (root v : Fin n) (path : Connected adj root v) (k : Nat) (missed : rounds adj root k v=false) :
    card (List.finRange n) (rounds adj root k)<card (List.finRange n) (rounds adj root (k+1)) := by
  obtain ⟨a,b,seen,fresh,edge⟩ := boundary path _ (root_reached adj root k) missed
  exact card_grows _ _ _ (fun u _ => step_keeps adj root _ u) b (List.mem_finRange b) fresh
    (step_adds adj root _ ((symmetric b a).trans edge) seen)

theorem growth_until_seen {n : Nat} (adj : Adj n) (symmetric : ∀ a b,adj a b=adj b a)
    (root v : Fin n) (path : Connected adj root v) (k : Nat) (missed : rounds adj root k v=false) :
    k+1≤card (List.finRange n) (rounds adj root k) := by
  induction k with
  | zero =>
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange root,root_reached adj root 0⟩)
  | succ k ih =>
    have old : rounds adj root k v=false := by
      cases found : rounds adj root k v
      · rfl
      · have new := step_keeps adj root _ v found
        change rounds adj root (k+1) v=true at new
        rw [missed] at new
        cases new
    have bound := ih old
    have growth := grows adj symmetric root v path k old
    omega

/-- The synchronous frontier used in the tour circuit needs at most n-1 rounds. -/
theorem exact_at_bound {n : Nat} (adj : Adj n) (symmetric : ∀ a b,adj a b=adj b a) (root v : Fin n) :
    rounds adj root (n-1) v=true ↔ Connected adj root v := by
  refine ⟨sound adj symmetric root (n-1) v,?_⟩
  intro path
  cases missed : rounds adj root (n-1) v
  · have upper := card_grows (List.finRange n) (rounds adj root (n-1)) (fun _ => true)
      (fun _ _ _ => rfl) v (List.mem_finRange v) missed rfl
    rw [FiniteRegions.full _ _ (fun _ _ => rfl),List.length_finRange] at upper
    have lower := growth_until_seen adj symmetric root v path (n-1) missed
    have := root.isLt
    omega
  · rfl

end NPFormal.BoundedFrontier
