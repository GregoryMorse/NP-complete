import NPFormal.CSP.TableTyping
import NPFormal.FiniteRegions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace TableSupport
open NPFormal FiniteDomainTables FiniteRegions

/- A batch removes only rows that lack a simultaneous match on an entire
    shared scope. This definition also permits single-row schedules. -/
namespace Network
variable {I A : Type}

structure Net (I A : Type) where
  indices : Enumeration I
  compatible : I → A → I → A → Bool

abbrev Rows (I A : Type) := I → List A
def Incl (s t : Rows I A) := ∀ i,s i ⊆ t i

theorem trans {r s t : Rows I A} (h : Incl r s) (g : Incl s t) : Incl r t :=
  fun i _ mem => g i (h i mem)

variable (p : Net I A)
def next (s : Rows I A) : Rows I A := fun i =>
  (s i).filter fun a => p.indices.values.all fun j => (s j).any (p.compatible i a j)

theorem step (s : Rows I A) (i : I) (a : A) :
    a∈next p s i ↔ a∈s i ∧ ∀ j,∃ b∈s j,p.compatible i a j b=true := by
  simp only [next,List.mem_filter,List.all_eq_true,p.indices.complete,true_implies,List.any_eq_true]

theorem smaller (s : Rows I A) : Incl (next p s) s :=
  fun i _ mem => ((step p s i _).mp mem).1

theorem mono {s t : Rows I A} (sub : Incl s t) : Incl (next p s) (next p t) := by
  intro i a h
  obtain ⟨hit,good⟩ := (step p s i a).mp h
  apply (step p t i a).mpr
  refine ⟨sub i hit,fun j => ?_⟩
  obtain ⟨b,seen,ok⟩ := good j
  exact ⟨b,sub j seen,ok⟩

inductive Trace (s : Rows I A) : Rows I A → Prop
  | start : Trace s s
  | batch {t u} : Trace s t → Incl (next p t) u → Incl u t → Trace s u

theorem upper {s t : Rows I A} (h : Trace p s t) : Incl t s := by
  induction h with
  | start => exact fun _ _ h => h
  | batch _ _ shrink ih => exact trans shrink ih

theorem keep {s t k : Rows I A} (h : Trace p s t) (inside : Incl k s)
    (saved : Incl k (next p k)) : Incl k t := by
  induction h with
  | start => exact inside
  | batch _ safe _ ih => exact trans (trans saved (mono p ih)) safe

def total (s : Rows I A) := mass p.indices.values (fun i => (s i).length)



theorem decreases (s : Rows I A) : next p s=s ∨ total p (next p s)<total p s := by
  have le (i : I) : (next p s i).length≤(s i).length := List.length_filter_le _ _
  by_cases lt : total p (next p s)<total p s
  · exact Or.inr lt
  left
  funext i
  apply List.filter_eq_self.mpr
  apply List.length_filter_eq_length_iff.mp
  have bound : total p (next p s)≤total p s := mass_le _ _ _ (fun j _ => le j)
  exact mass_equal p.indices.values (fun j => (next p s j).length) (fun j => (s j).length)
    (fun j _ => le j) (Nat.le_antisymm bound (Nat.le_of_not_gt lt)) i (p.indices.complete i)

def settle (s : Rows I A) : Nat → Rows I A
  | 0 => s
  | fuel+1 =>
    let t := next p s
    if total p t<total p s then settle t fuel else s

def core (s : Rows I A) := settle p s (total p s)

theorem fixed (s : Rows I A) (fuel : Nat) (enough : total p s≤fuel) :
    next p (settle p s fuel)=settle p s fuel := by
  induction fuel generalizing s with
  | zero =>
    exact (decreases p s).resolve_right (by omega)
  | succ k ih =>
    rw [settle]
    split
    · exact ih _ (by omega)
    · exact (decreases p s).resolve_right (by assumption)

theorem reachable (s : Rows I A) (fuel : Nat) : Trace p s (settle p s fuel) := by
  suffices ∀ t,Trace p s t → Trace p s (settle p t fuel) from this s .start
  induction fuel with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro t h
    rw [settle]
    split
    · exact ih _ (.batch h (fun _ _ mem => mem) (smaller p t))
    · exact h

theorem least {s t : Rows I A} (h : Trace p s t) : Incl (core p s) t := by
  apply keep p h (upper p (reachable p s _))
  have eq : next p (core p s)=core p s := fixed p s _ (Nat.le_refl _)
  change Incl (core p s) (next p (core p s))
  rw [eq]
  exact fun _ _ mem => mem

theorem stable {s t : Rows I A} (h : Trace p s t) (eq : next p t=t) : Incl t (core p s) :=
  keep p (reachable p s _) (upper p h) (by rw [eq]; exact fun _ _ mem => mem)

end Network

end TableSupport
