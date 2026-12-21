import NPFormal.HallPrefix

set_option autoImplicit false
set_option warningAsError true

/-! The two projections use implication-only semantics. Neither the input
choices nor the auxiliary thresholds need unique satisfying extensions. -/
namespace NPFormal.HallTransport

/-- A partial functional relation transports arbitrary addresses.
The output can be arbitrary on every unused site. -/
theorem transport {I J A : Type} (rel : I → J → Prop)
    (exclusive : ∀ i r j, rel i j → rel r j → i = r)
    (source : I → A) (fallback : A) :
    ∃ target : J → A, ∀ i j, rel i j → target j = source i := by
  classical
  refine ⟨fun j => if h : ∃ i, rel i j then source h.choose else fallback, ?_⟩
  intro i j hij
  have h : ∃ r, rel r j := ⟨i,hij⟩
  dsimp only
  rw [dite_eq_left h]
  exact congrArg source (exclusive _ i j h.choose_spec hij)

/-- The low bits separate all valid zero-based demand IDs. -/
theorem distinguish {p b : Nat} (fits : p ≤ 2^b) (i r : Fin p)
    (same : (fun a : Fin b => i.val.testBit a.val) =
            (fun a : Fin b => r.val.testBit a.val)) : i = r := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases small : t < b
  · exact congrFun same ⟨t,small⟩
  have room : p ≤ 2^t :=
    Nat.le_trans fits (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt room),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le r.isLt room)]

/-- Copy a demand address to its sites and then to their active colours.
Equality with an output address is the final Hall cell. -/
theorem addresses {c b : Nat} {J : Type}
    (code : Fin (c+1) → Fin b → Bool)
    (different : ∀ i r, code i = code r → i = r)
    (pick : Fin (c+1) → J → Prop) (active : J → Prop) (paint : J → Fin c → Prop)
    (row : ∀ i, ∃ j, pick i j)
    (onSite : ∀ i r j, pick i j → pick r j → i = r)
    (link : ∀ i j, pick i j → active j)
    (palette : ∀ j, active j → ∃ h, paint j h)
    (onColour : ∀ j l h, active j → active l → paint j h → paint l h → j = l) :
    False := by
  obtain ⟨site,first⟩ := transport pick onSite code (fun _ => false)
  obtain ⟨output,second⟩ := transport (fun j h => active j ∧ paint j h)
    (fun j l h x y => onColour j l h x.1 y.1 x.2 y.2) site (fun _ => false)
  apply HallPrefix.rectangle (fun i h => output h = code i)
  · intro i
    obtain ⟨j,hj⟩ := row i
    have live := link i j hj
    obtain ⟨h,hh⟩ := palette j live
    exact ⟨h,(second j h ⟨live,hh⟩).trans (first i j hj)⟩
  · intro i r h a d
    exact different i r (a.symm.trans d)

def steps (p n b : Nat) : Nat :=
  let c := p-1
  n*p*b + 2*n*c*b + p*c*(1+b) + c*(p*(p-1)/2) + n*p*c + n*p + p +
    HallPrefix.additions c

def fresh (p n b : Nat) : Nat :=
  let c := p-1
  n*b + c*b + p*c + HallPrefix.fresh c

example : steps 4 65 2 = 2477 := by decide
example : steps 4 90 2 = 3377 := by decide
example : steps 8 160 3 = 22383 := by decide
example : steps 8 170 3 = 23683 := by decide
example : steps 30 30 5 = 145790 := by decide
example : steps 20 20 5 = 44125 := by decide

/-- A Boolean diagonal starting true and ending false must drop. -/
theorem drop (f : Nat → Prop) (L : Nat) (start : f 0) (stop : ¬ f (L+1)) :
    ∃ j, j ≤ L ∧ f j ∧ ¬ f (j+1) := by
  induction L with
  | zero => exact ⟨0,Nat.le_refl _,start,stop⟩
  | succ L ih =>
    by_cases h : f (L+1)
    · exact ⟨L+1,Nat.le_refl _,h,stop⟩
    obtain ⟨j,hj,a,b⟩ := ih h
    exact ⟨j,by omega,a,b⟩

/-- F i j asserts that the first i inputs have reached threshold j.
The emitter nests each row by conjunction so a higher flag implies a
lower one even when the input counter only has forward clauses. -/
theorem omissions {k L : Nat} (F : Nat → Nat → Prop) (x : Nat → Prop)
    (group : Nat → Fin k)
    (zero : ∀ i, F i 0) (overflow : ∀ i, ¬ F i (L+1))
    (nested : ∀ i j t, j ≤ t → F i t → F i j)
    (carry : ∀ i j, F i j → F (i+1) j)
    (step : ∀ i j, i ≤ k+L → F i j → x i → F (i+1) (j+1))
    (clique : ∀ i u, i ≤ k+L → u ≤ k+L → group i = group u → ¬ x i → ¬ x u → i = u) :
    False := by
  let gap (r : Fin (k+1)) (h : Fin k) :=
    ∃ j, j ≤ L ∧ group (r.val+j) = h ∧ F (r.val+j) j ∧ ¬ F (r.val+j+1) (j+1)
  apply HallPrefix.rectangle gap
  · intro r
    obtain ⟨j,hj,a,b⟩ := drop (fun j => F (r.val+j) j) L (zero _) (overflow _)
    exact ⟨group (r.val+j),j,hj,rfl,a,b⟩
  · intro r s h a b
    obtain ⟨j,hj,gj,pj,qj⟩ := a
    obtain ⟨t,ht,gt,pt,qt⟩ := b
    have same := clique _ _ (by omega : r.val+j ≤ k+L) (by omega : s.val+t ≤ k+L)
      (gj.trans gt.symm) (fun hx => qj (step _ _ (by omega) pj hx))
      (fun hx => qt (step _ _ (by omega) pt hx))
    rw [← same] at pt qt
    apply Fin.ext
    by_cases a : j < t
    · exact False.elim (qj (carry _ _ (nested _ _ _ a pt)))
    by_cases b : t < j
    · exact False.elim (qt (carry _ _ (nested _ _ _ b pj)))
    omega

/-- Interpret the exposed triangular part of a forward counter as raw
flags. Conjoining smaller flags repairs monotonicity without requiring
any reverse direction of the sequential encoding. -/
theorem fromForward {k L : Nat} (T : Nat → Nat → Prop) (x : Nat → Prop)
    (group : Nat → Fin k)
    (zero : ∀ i, T i 0) (overflow : ∀ i, ¬ T i (L+1))
    (carry : ∀ i j, T i j → T (i+1) j)
    (step : ∀ i j, i ≤ k+L → T i j → x i → T (i+1) (j+1))
    (clique : ∀ i u, i ≤ k+L → u ≤ k+L → group i = group u → ¬ x i → ¬ x u → i = u) :
    False := by
  apply omissions (L := L) (fun i j => ∀ a, a ≤ j → T i a) x group
  · intro i a ha
    exact (by omega : a = 0).symm ▸ zero i
  · exact fun i h => overflow i (h _ (Nat.le_refl _))
  · exact fun _ _ _ le h a ha => h a (Nat.le_trans ha le)
  · exact fun i _ h a ha => carry i a (h a ha)
  · intro i j bound h hx a ha
    cases a with
    | zero => exact zero _
    | succ a => exact step i a bound (h a (by omega)) hx
  · exact clique

end NPFormal.HallTransport
