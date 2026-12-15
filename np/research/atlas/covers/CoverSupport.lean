import CoverMatching
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CoverSupport
open PermutationMatrix CoverSearch CoverMatching

variable {n : Nat}

/-- Contract the matched pairs. A step is an allowed arc into a column
    followed by the reverse of that column's assigned arc. -/
inductive Reach (r : Adj n) (m : Permutation n) (a : Fin n) : Fin n → Prop
  | start : Reach r m a a
  | step {i j : Fin n} : Reach r m a i → r i (m.val j) = true → Reach r m a j

theorem no_extra (r : Adj n) (m : Permutation n) (a : Fin n) (k : Nat) (s : Rows n)
    (reachable : ∀ i ∈ seen s, Reach r m a i) :
    ∀ i ∈ seen (grow r m k s), Reach r m a i := by
  induction k generalizing s with
  | zero => exact reachable
  | succ k ih =>
    rw [grow]
    cases eq : choices r m s with
    | nil => exact reachable
    | cons h tail =>
      obtain ⟨t,j⟩ := h
      apply ih
      intro i hi
      rcases List.mem_cons.mp hi with rfl|visit
      · obtain ⟨ht,_,edge⟩ := (choice_iff r m s t i).mp (by rw [eq]; exact List.mem_cons_self)
        exact .step (reachable t.1 (List.mem_map.mpr ⟨t,ht,rfl⟩)) edge
      exact reachable i visit

theorem reach_iff (r : Adj n) (m : Permutation n) (ok : Fits r m) (a i : Fin n) :
    i ∈ seen (explore r m a) ↔ Reach r m a i := by
  constructor
  · exact no_extra r m a n [(a,m)] (by simp [seen,Reach.start]) i
  obtain ⟨good,done⟩ := explore_correct r m a (fun j _ => ok j)
  intro path
  induction path with
  | start => exact good.root
  | step _ edge ih => exact done _ ih _ edge

def Used (r : Adj n) (i j : Fin n) : Prop :=
  ∃ p : Permutation n, Fits r p ∧ p.val i = j

theorem used_iff (r : Adj n) (m : Permutation n) (ok : Fits r m) (a i : Fin n) :
    Used r i (m.val a) ↔ r i (m.val a) = true ∧ i ∈ seen (explore r m a) := by
  obtain ⟨good,done⟩ := explore_correct r m a (fun j _ => ok j)
  constructor
  · rintro ⟨p,hp,e⟩
    exact ⟨e ▸ hp i,forced r m a _ good done p hp i e⟩
  rintro ⟨edge,hit⟩
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hit
  refine ⟨t.2,?_,good.free _ ht⟩
  intro j
  by_cases eq : j = t.1
  · rw [eq,good.free t ht]
    exact edge
  exact good.legal _ ht _ eq

/-- This is the SCC test used by the Python pass. It works for any
    perfect matching, independently of augmenting-path tie breaking. -/
theorem alternating_iff (r : Adj n) (m : Permutation n) (ok : Fits r m) (a i : Fin n) :
    Used r i (m.val a) ↔
      r i (m.val a) = true ∧ Reach r m i a ∧ Reach r m a i := by
  rw [used_iff r m ok,reach_iff r m ok]
  exact ⟨fun ⟨e,path⟩ => ⟨e,.step .start e,path⟩,fun ⟨e,_,path⟩ => ⟨e,path⟩⟩

/-- Each column is processed once. Keep only the reachable rows, so the
    temporary alternating permutations need not be stored in the output. -/
def columns (r : Adj n) (m : Permutation n) : List (Fin n × List (Fin n)) :=
  (List.finRange n).map fun a => (m.val a,seen (explore r m a))

def support (r : Adj n) : Adj n :=
  match solve r with
  | none => fun _ _ => false
  | some m =>
    let bank := columns r m
    fun i j => r i j && bank.any (fun c => c.1 == j && c.2.contains i)

theorem support_iff (r : Adj n) (i j : Fin n) : support r i j = true ↔ Used r i j := by
  unfold support
  cases eq : solve r with
  | none =>
    exact ⟨fun h => by contradiction,
      fun ⟨p,h,_⟩ => False.elim ((complete r).mp eq ⟨p,h⟩)⟩
  | some m =>
    have ok := sound r m eq
    simp [columns,List.any_eq_true]
    constructor
    · rintro ⟨e,a,rfl,ha⟩
      exact (used_iff r m ok a i).mpr ⟨e,ha⟩
    · intro h
      obtain ⟨a,rfl⟩ := m.property.2 j
      obtain ⟨e,ha⟩ := (used_iff r m ok a i).mp h
      exact ⟨e,a,rfl,ha⟩

theorem preserves (r : Adj n) (p : Permutation n) : Fits (support r) p ↔ Fits r p := by
  constructor
  · intro h i
    obtain ⟨q,hq,e⟩ := (support_iff _ _ _).mp (h i)
    exact e ▸ hq i
  · exact fun h i => (support_iff _ _ _).mpr ⟨p,h,rfl⟩

end NPFormal.CoverSupport
