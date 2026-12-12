import TripleBridge
import Init.Data.List.Perm

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PositiveNaeAnchor
open TripleBridge

abbrev Edge (n : Nat) := Fin n × Fin n × Fin n

def Simple {n : Nat} (e : Edge n) : Prop :=
  e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2

def eval {n : Nat} (w : Fin n → Bool) (e : Edge n) : Bool :=
  truth false (w e.1) (w e.2.1) (w e.2.2)

def positive {n : Nat} (e : Edge n) : Triple n :=
  ⟨⟨e.1,true⟩,⟨e.2.1,true⟩,⟨e.2.2,true⟩⟩

def image {n m : Nat} (f : Fin n → Fin m) (e : Edge n) : Edge m :=
  (f e.1,f e.2.1,f e.2.2)

def full : List (Edge 5) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]

def phase : List (Edge 5) := full.take 9

abbrev Fixed (w : Fin 5 → Bool) : Prop :=
  w 1 = w 0 ∧ w 2 = !w 0 ∧ w 3 = !w 0 ∧ w 4 = !w 0

def phaseWord (b : Bool) (i : Fin 5) : Bool := if i.val < 2 then b else !b

theorem phase_semantics (w : Fin 5 → Bool) :
    (phase.all (eval w)) = true ↔ Fixed w := by
  have localRule (a b c d e : Bool) :
      (truth false a b c && truth false a b d && truth false a b e &&
        truth false a c d && truth false a c e && truth false a d e &&
        truth false b c d && truth false b c e && truth false b d e) = true ↔
      b = a ∧ c = !a ∧ d = !a ∧ e = !a := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  simp [phase,full,eval,Fixed,Bool.and_assoc]
  simpa [Bool.and_assoc] using localRule (w 0) (w 1) (w 2) (w 3) (w 4)

theorem clique_unsat (w : Fin 5 → Bool) : full.all (eval w) = false := by
  have no (a b c d e : Bool) :
      (truth false a b c && truth false a b d && truth false a b e &&
        truth false a c d && truth false a c e && truth false a d e &&
        truth false b c d && truth false b c e && truth false b d e &&
        truth false c d e) = false := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  simpa [full,eval,Bool.and_assoc] using no (w 0) (w 1) (w 2) (w 3) (w 4)

theorem phase_word (b : Bool) : phase.all (eval (phaseWord b)) = true := by
  apply (phase_semantics _).mpr
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem full_simple : ∀ e ∈ full, Simple e := by
  intro e h
  simp [full] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Simple <;> decide

theorem phase_simple (e : Edge 5) (mem : e ∈ phase) : Simple e :=
  full_simple e (List.mem_of_mem_take mem)

theorem image_simple {n m : Nat} (f : Fin n → Fin m) (injective : Function.Injective f)
    {e : Edge n} (h : Simple e) : Simple (image f e) :=
  ⟨fun eq => h.1 (injective eq),fun eq => h.2.1 (injective eq),fun eq => h.2.2 (injective eq)⟩

theorem two_rows (a b f : Bool) :
    (truth false a b f && truth false a b (!f)) = (a != b) := by
  cases a <;> cases b <;> cases f <;> decide

theorem swap (a b c : Bool) : truth false a b c = truth false b a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem tail_swap (a b c : Bool) : truth false a b c = truth false a c b := by
  cases a <;> cases b <;> cases c <;> decide

theorem repeat_left (a b : Bool) : truth false a a b = (a != b) := by
  cases a <;> cases b <;> decide

theorem opposite_left (a b : Bool) : truth false a (!a) b = true := by
  cases a <;> cases b <;> decide

private def cut (e : Edge 5) (i : Fin 5) : Bool := decide (i = e.1 ∨ i = e.2.1 ∨ i = e.2.2)

private def fixedCheck (w : Fin 5 → Bool) : Bool := decide (Fixed w)

private theorem all_separators :
    phase.all (fun e => !fixedCheck (cut e) && (phase.erase e).all (eval (cut e))) = true := by
  decide

theorem phase_minimum (rows : List (Edge 5)) (layout : rows ⊆ phase)
    (forces : ∀ w, rows.all (eval w) = true → Fixed w) : 9 ≤ rows.length := by
  have nodup : phase.Nodup := by decide
  have required : phase ⊆ rows := by
    intro e mem
    apply Classical.byContradiction
    intro omitted
    obtain ⟨bad,passing⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_separators e mem)
    have sat : rows.all (eval (cut e)) = true := List.all_eq_true.mpr (fun x seen =>
      List.all_eq_true.mp passing x ((List.mem_erase_of_ne (show x ≠ e from fun eq => omitted (eq ▸ seen))).mpr (layout seen)))
    have fixed := forces _ sat
    rw [show fixedCheck (cut e) = true from decide_eq_true fixed] at bad
    contradiction
  exact nodup.length_le_of_subset required

theorem opposite_pins_need_five {n : Nat} (rows : List (Edge n)) (s t : Fin n) (different : s ≠ t)
    (simple : ∀ e ∈ rows, Simple e)
    (forces : ∀ w, rows.all (eval w) = true → w s ≠ w t) : 5 ≤ n := by
  let w : Fin n → Bool := fun i => decide (i = s ∨ i = t)
  have usable : w s = true ∧ w t = true := by simp [w]
  by_cases size : 5 ≤ n
  · exact size
  · have allRows (e : Edge n) (mem : e ∈ rows) : eval w e = true := by
      obtain ⟨a,b,c⟩ := e
      obtain ⟨ab,ac,bc⟩ := simple (a,b,c) mem
      change a ≠ b at ab
      change a ≠ c at ac
      change b ≠ c at bc
      have cannotTrue : ¬ (w a = true ∧ w b = true ∧ w c = true) := by
        simp only [w,decide_eq_true_eq]
        rintro ⟨aS | aT,bS | bT,cS | cT⟩ <;> simp_all
      have cannotFalse : ¬ (w a = false ∧ w b = false ∧ w c = false) := by
        intro h
        have distinct (i : Fin n) (no : w i = false) : i ≠ s ∧ i ≠ t := by simpa [w] using no
        obtain ⟨as',at'⟩ := distinct a h.1
        obtain ⟨bs',bt'⟩ := distinct b h.2.1
        obtain ⟨cs',ct'⟩ := distinct c h.2.2
        have five : ([a,b,c,s,t] : List (Fin n)).Nodup := by
          simp [List.nodup_cons,ab,ac,bc,as',at',bs',bt',cs',ct',different]
        have subset : ([a,b,c,s,t] : List (Fin n)) ⊆ List.finRange n := fun i _ => List.mem_finRange i
        have := five.length_le_of_subset subset
        simpa using size (by simpa using this)
      unfold eval
      change truth false (w a) (w b) (w c) = true
      cases ha : w a <;> cases hb : w b <;> cases hc : w c <;>
        simp_all [truth,FiniteRegions.indicator]
    exact False.elim (forces w (List.all_eq_true.mpr allRows) (usable.1.trans usable.2.symm))

end NPFormal.PositiveNaeAnchor
