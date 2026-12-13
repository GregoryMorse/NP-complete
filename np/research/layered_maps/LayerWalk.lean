import NPFormal.GraphMap.OrderedGraphSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace Layered
open NPFormal FiniteDomainTables TableIncidence

variable {s : Nat}

abbrev Edges (s : Nat) := Fin s → Fin s → Bool

/-- Layer identification must follow from strict increase alone. -/
def Rigid (e : Edges s) : Prop :=
  ∀ f : Fin s → Fin s, (∀ a b, e a b=true → (f a).val < (f b).val) → ∀ i, f i=i

theorem path_iff (e : Edges s) (forward : ∀ a b, e a b=true → a.val < b.val) :
    Rigid e ↔ ∀ a b, b.val=a.val+1 → e a b=true := by
  constructor
  · intro rigid i j step
    by_cases h : e i j=true
    · exact h
    let f := fun a => if a=i then j else a
    have preserves : ∀ a b, e a b=true → (f a).val < (f b).val := by
      intro a b edge
      have lt := forward a b edge
      by_cases ha : a=i
      · subst a
        have hb : b≠j := fun eq => h (eq ▸ edge)
        have ne : b≠i := by omega
        simp only [f,ite_eq_left rfl,ite_eq_right ne]
        omega
      · dsimp [f]
        split <;> split <;> omega
    have fixed := rigid f preserves i
    simp [f] at fixed
    omega
  · intro allEdges f grows i
    have distance (a b : Fin s) (h : a.val ≤ b.val) :
        (f a).val + b.val ≤ (f b).val + a.val := by
      obtain ⟨b,hb⟩ := b
      simp only at h ⊢
      induction b with
      | zero => have eq : a=⟨0,hb⟩ := Fin.ext (by simp; omega)
                rw [eq]; exact Nat.le_refl _
      | succ k ih =>
        by_cases eq : a.val=k+1
        · rw [show a=⟨k+1,hb⟩ from Fin.ext eq]; exact Nat.le_refl _
        · let c : Fin s := ⟨k,by omega⟩
          have prev := ih c.isLt (by omega)
          have next := grows c ⟨k+1,hb⟩ (allEdges _ _ rfl)
          dsimp [c] at prev next
          omega
    have pos := i.isLt
    have lo := distance ⟨0,by omega⟩ i (Nat.zero_le _)
    have hi := distance i ⟨s-1,by omega⟩ (by simp; omega)
    simp only at lo hi
    omega

def mandatory (p : Instance) : Edges (order p) :=
  fun i j => IncidenceDecisions.neededBit p i j || j.val==i.val+1

theorem required (p : Instance) (i j : Fin (order p)) :
    mandatory p i j=true ↔ needed p i j ∨ j.val=i.val+1 := by
  simp [mandatory,IncidenceDecisions.needed_iff]

theorem forward (p : Instance) (i j : Fin (order p)) (h : mandatory p i j=true) :
    i.val < j.val := by
  rcases (required p i j).mp h with ⟨v,t,rfl,rfl,_⟩ | succ
  · exact left_before_right p v t
  · omega

theorem rigidity (p : Instance) : Rigid (mandatory p) :=
  (path_iff _ (forward p)).mpr (fun i j h => (required p i j).mpr (.inr h))

theorem least (p : Instance) (e : Edges (order p))
    (increasing : ∀ i j, e i j=true → i.val<j.val)
    (keep : ∀ i j, needed p i j → e i j=true) (rigid : Rigid e) :
    ∀ i j, mandatory p i j=true → e i j=true :=
  fun i j edge => ((required p i j).mp edge).elim (keep i j) ((path_iff e increasing).mp rigid i j)

end Layered
