import Scopes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.ContactGuards
open AtlasScopes

/-- Two terminals, one possible edge between them and an arbitrary simple
    graph on the helper bits. The two incidence lists need not be disjoint.
    The separate scoring edge from the external input to the clone is soft. -/
structure Guard where
  n : Nat
  direct : Bool
  left : List (Fin n)
  right : List (Fin n)
  inside : List (Fin n × Fin n)
  leftSimple : left.Nodup
  rightSimple : right.Nodup
  ordered : ∀ e ∈ inside, e.1.val < e.2.val
  simple : inside.Nodup

def size (g : Guard) : Nat :=
  g.direct.toNat + g.left.length + g.right.length + g.inside.length

def taps {n : Nat} (xs : List (Fin n)) (b : Bool) (x : Fin n → Bool) : Nat :=
  xs.countP (fun i => b != x i)

def inner (g : Guard) (x : Fin g.n → Bool) : Nat :=
  g.inside.countP (fun e => x e.1 != x e.2)

def score (g : Guard) (b c : Bool) (x : Fin g.n → Bool) : Nat :=
  (if b = c then 0 else g.direct.toNat) + taps g.left b x + taps g.right c x + inner g x

/-- It is enough for the correct clone to win in one adverse setting
    a = c of the external input. The wrong clone then gains one soft edge.
    The lower bound does not require the maximizing helper word to be unique. -/
def wins (g : Guard) (b c : Bool) (x : Fin g.n → Bool) : Prop :=
  ∀ y, score g b (!c) y + 1 < score g b c x

def strict (g : Guard) (neg : Bool) : Prop :=
  ∀ b, ∃ x, wins g b (b != neg) x

theorem flip (g : Guard) (b c : Bool) (x : Fin g.n → Bool) :
    score g (!b) c x = score g b (!c) (fun i => !(x i)) := by
  have inv (p q : Bool) : ((!p) != !q) = (p != q) := by cases p <;> cases q <;> decide
  have half (p q : Bool) : (p != !q) = ((!p) != q) := by cases p <;> cases q <;> decide
  simp only [score,taps,inner,inv,half]
  cases b <;> cases c <;> rfl

theorem degree (g : Guard) (b c : Bool) (x : Fin g.n → Bool) (h : wins g b c x) :
    let d := if b = c then 0 else g.direct.toNat
    2 ≤ d + taps g.left b x ∧ 2 ≤ d + taps g.right c x := by
  have l := h (fun i => !(x i))
  rw [← flip] at l
  have r := h x
  unfold score at l r
  omega

theorem terminals_opposite (g : Guard) (b c : Bool) (x : Fin g.n → Bool)
    (h : wins g b c x) (ne : b ≠ c) : 1 ≤ g.inside.length := by
  have align : (!c) = b := by cases b <;> cases c <;> simp_all
  have all (xs : List (Fin g.n)) : taps xs b (fun _ => !b) = xs.length := by
    apply List.countP_eq_length.mpr
    intro i _
    cases b <;> rfl
  have worse := h (fun _ => !b)
  rw [align,score,ite_eq_left rfl,all,all,score,ite_eq_right ne] at worse
  have l : taps g.left b x ≤ g.left.length := List.countP_le_length
  have r : taps g.right c x ≤ g.right.length := List.countP_le_length
  have t : inner g x ≤ g.inside.length := List.countP_le_length
  cases hd : g.direct <;> simp [hd] at worse <;> omega

/-- Arbitrary two-terminal guards, without a path-decomposition hypothesis. -/
theorem minimum (g : Guard) (b c : Bool) (x : Fin g.n → Bool) (h : wins g b c x) :
    2 ≤ g.n ∧ 4 ≤ size g := by
  have ⟨hl,hr⟩ := degree g b c x h
  have l : taps g.left b x ≤ g.left.length := List.countP_le_length
  have r : taps g.right c x ≤ g.right.length := List.countP_le_length
  unfold size
  by_cases eq : b = c
  · rw [ite_eq_left eq] at hl hr
    have cap : g.left.length ≤ g.n := by
      simpa using g.leftSimple.length_le_of_subset
        (show g.left ⊆ List.finRange g.n from fun i _ => List.mem_finRange i)
    omega
  · rw [ite_eq_right eq] at hl hr
    have one := terminals_opposite g b c x h eq
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil g.inside (show g.inside ≠ [] from
      fun t => by rw [t] at one; contradiction)
    have lt := g.ordered e he
    have top := e.2.isLt
    cases hd : g.direct <;> simp only [hd,Bool.toNat_true,Bool.toNat_false] at * <;> omega

theorem tight_shape (g : Guard) (b c : Bool) (x : Fin g.n → Bool)
    (h : wins g b c x) (four : size g = 4) :
    if b = c then
      g.direct = false ∧ g.left.length = 2 ∧ g.right.length = 2 ∧ g.inside.length = 0
    else g.direct = true ∧ g.left.length = 1 ∧ g.right.length = 1 ∧ g.inside.length = 1 := by
  have ⟨hl,hr⟩ := degree g b c x h
  have l : taps g.left b x ≤ g.left.length := List.countP_le_length
  have r : taps g.right c x ≤ g.right.length := List.countP_le_length
  unfold size at four
  split
  next eq =>
    rw [ite_eq_left eq] at hl hr
    have d : g.direct = false := by cases hd : g.direct <;> simp [hd] at four ⊢ <;> omega
    exact ⟨d,by omega,by omega,by omega⟩
  next ne =>
    rw [ite_eq_right ne] at hl hr
    have one := terminals_opposite g b c x h ne
    have d : g.direct = true := by
      cases hd : g.direct <;> simp [hd] at hl hr four ⊢ <;> omega
    rw [d,Bool.toNat_true] at hl hr four
    exact ⟨d,by omega,by omega,by omega⟩

def squareGuard (neg : Bool) : Guard :=
  if neg then ⟨2,true,[1],[0],[(0,1)],by decide,by decide,by decide,by decide⟩
  else ⟨2,false,[0,1],[0,1],[],by decide,by decide,by decide,by decide⟩

theorem attained (neg : Bool) :
    strict (squareGuard neg) neg ∧ (squareGuard neg).n = 2 ∧ size (squareGuard neg) = 4 := by
  cases neg
  · refine ⟨?_,rfl,rfl⟩
    intro b
    refine ⟨fun _ => !b,fun y => ?_⟩
    change Fin 2 → Bool at y
    cases b <;> cases h : y 0 <;> cases k : y 1 <;> simp [score,squareGuard,taps,inner,h,k]
  · refine ⟨?_,rfl,rfl⟩
    intro b
    refine ⟨fun i => if i.val = 0 then b else !b,fun y => ?_⟩
    change Fin 2 → Bool at y
    cases b <;> cases h : y 0 <;> cases k : y 1 <;> simp [score,squareGuard,taps,inner,h,k]

end NPFormal.ContactGuards
