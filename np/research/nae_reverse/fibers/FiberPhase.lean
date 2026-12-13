import FiberBanks
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeFibers
open NPFormal

def invert {h : Nat} (w : Fin h → Bool) := fun i => !(w i)

theorem twice {h : Nat} (w : Fin h → Bool) : invert (invert w)=w := by
  funext i
  simp [invert]

def signed {h : Nat} (a : Signal (Fin h → Bool)) :=
  a.slot.val=8 → ∀ w,a.inner (invert w) = !(a.inner w)

def Symmetric (b : Block) := ∀ r∈b.rs,signed r.1 ∧ signed r.2.1 ∧ signed r.2.2

theorem flipInput : ∀ (i : Slot) (a b : Bool) (x : Fin 16), (i.val=8 → b = !a) →
    input i b (15-x.val) = !input i a x.val := by decide

theorem flipResponse (b : Block) (s : Symmetric b) (x : Fin 16) (w : Fin b.h → Bool) :
    test b.rs (15-x.val) (invert w)=test b.rs x.val w := by
  have inv (u v t : Bool) : unequal (!u) (!v) (!t)=unequal u v t := by
    cases u <;> cases v <;> cases t <;> rfl
  have rev (a : Signal (Fin b.h → Bool)) (h : signed a) :
      value a (15-x.val) (invert w) = !value a x.val w :=
    flipInput _ _ _ _ (fun eq => h eq w)
  have same (r : Row (Fin b.h → Bool)) (m : r∈b.rs) :
      row r (15-x.val) (invert w)=row r x.val w := by
    obtain ⟨a,c,d⟩ := s r m
    simp only [row,rev _ a,rev _ c,rev _ d,inv]
  apply Bool.eq_iff_iff.mpr
  simp only [test,List.all_eq_true]
  exact ⟨fun h r m => (same r m).symm.trans (h r m),
    fun h r m => (same r m).trans (h r m)⟩

theorem flipCount (b : Block) (s : Symmetric b) (x : Fin 16) :
    fiber b (15-x.val)=fiber b x.val := by
  let ws := CanonicalColumns.columns b.h
  let e : WitnessEquiv (Fin b.h → Bool) (Fin b.h → Bool) := ⟨invert,invert,twice,twice⟩
  have perm : ws.values.Perm (ws.values.map invert) :=
    (List.perm_ext_iff_of_nodup ws.nodup (ws.map e).nodup).mpr
      (fun w => ⟨fun _ => (ws.map e).complete w,fun _ => ws.complete w⟩)
  apply (perm.filter (test b.rs (15-x.val))).length_eq.trans
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  exact fun w _ => flipResponse b s x w

/-- Uniformity for the seven pinned positive inputs suffices for
all signed NAE gadgets whose private literals invert with the phase. -/
theorem pinned (b : Block) (s : Symmetric b) (zero : fiber b 0=0) (q : Nat) (pos : 0<q)
    (yes : ∀ i,0<i → i<8 → fiber b i=q) : Fits true 3 b := by
  have base (i : Nat) (hi : i<8) : fiber b i = if 0<i then q else 0 := by
    split
    · exact yes _ (by omega) hi
    · rw [show i=0 by omega,zero]
  refine ⟨q,pos,?_⟩
  intro x
  simp only [wideWant,ite_true]
  by_cases lo : x.val<8
  · rw [base x.val lo]
    split <;> split <;> omega
  · rw [← flipCount b s x,base _ (by omega)]
    split <;> split <;> omega

theorem rawMultiplier (b : Block) (s : Symmetric b) (zero : fiber b 0+fiber b 15=0)
    (q : Nat) (pos : 0<q) (yes : ∀ i,0<i → i<8 → fiber b i+fiber b (15-i)=q) :
    2∣q ∧ Fits true 3 b := by
  have lift (i : Nat) (l : 0<i) (u : i<8) : 2*fiber b i=q := by
    have eq := yes i l u
    rw [show fiber b (15-i)=fiber b i from flipCount b s ⟨i,by omega⟩] at eq
    omega
  have first := lift 1 (by decide) (by decide)
  refine ⟨⟨fiber b 1,first.symm⟩,pinned b s (by omega) (fiber b 1) (by omega) ?_⟩
  intro i l u
  have := lift i l u
  omega

end NaeFibers
