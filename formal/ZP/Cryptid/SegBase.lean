module

public import ZP.SymExec

@[expose] public section

/-!
# Shared vocabulary of the cryptid segment files

The generated segment files (`ZP/Cryptid/<X>Seg.lean`, `formal/scripts/segkit.py`) check runs of a
4-symbol logical machine (`B M 0 1` = `0 1 2 3`) with `ZP/SymExec.lean`; their words range over the
symbol sets below.
-/

namespace ZP.Cry

def S0 : List Nat := [0]
def S1 : List Nat := [1]
def S12 : List Nat := [1, 2]
def S13 : List Nat := [1, 3]
def S123 : List Nat := [1, 2, 3]
def S0123 : List Nat := [0, 1, 2, 3]
def S23 : List Nat := [2, 3]

def W12 (w : List Nat) : Prop := ∀ a ∈ w, a ∈ S12
def W13 (w : List Nat) : Prop := ∀ a ∈ w, a ∈ S13
def W123 (w : List Nat) : Prop := ∀ a ∈ w, a ∈ S123
/-- Any word over the four symbols (a frame the segment never reads). -/
def W0123 (w : List Nat) : Prop := ∀ a ∈ w, a ∈ S0123
def W23 (w : List Nat) : Prop := ∀ a ∈ w, a ∈ S23

theorem rep0 (n : Nat) : ∀ a ∈ List.replicate n 0, a ∈ S0 := by
  intro a h
  rw [List.eq_of_mem_replicate h]
  simp [S0]

theorem map_constF (c : Nat) : ∀ l : List Nat, l.map (Fn.const c).app = List.replicate l.length c
  | [] => rfl
  | _ :: l => congrArg (c :: ·) (map_constF c l)

theorem rep_one {α : Type} (a : α) : List.replicate 1 a = [a] := rfl

theorem W123.app {u v : List Nat} (hu : W123 u) (hv : W123 v) : W123 (u ++ v) := by
  intro a h
  rcases List.mem_append.1 h with h | h
  · exact hu a h
  · exact hv a h

theorem W13.app {u v : List Nat} (hu : W13 u) (hv : W13 v) : W13 (u ++ v) := by
  intro a h
  rcases List.mem_append.1 h with h | h
  · exact hu a h
  · exact hv a h

theorem W13.w {u : List Nat} (h : W13 u) : W123 u := by
  intro a ha
  have := h a ha
  simp [S13] at this
  rcases this with rfl | rfl <;> simp [S123]

theorem W12.w {u : List Nat} (h : W12 u) : W123 u := by
  intro a ha
  have := h a ha
  simp [S12] at this
  rcases this with rfl | rfl <;> simp [S123]

theorem W123.nil : W123 [] := fun _ h => nomatch h
theorem W13.nil : W13 [] := fun _ h => nomatch h

theorem W123.cons {a : Nat} {u : List Nat} (ha : a = 1 ∨ a = 2 ∨ a = 3) (h : W123 u) : W123 (a :: u) := by
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · rcases ha with rfl | rfl | rfl <;> simp [S123]
  · exact h b hb

theorem W13.cons {a : Nat} {u : List Nat} (ha : a = 1 ∨ a = 3) (h : W13 u) : W13 (a :: u) := by
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · rcases ha with rfl | rfl <;> simp [S13]
  · exact h b hb

theorem W13.rep {a n : Nat} (ha : a = 1 ∨ a = 3) : W13 (List.replicate n a) := by
  intro b hb
  rw [List.eq_of_mem_replicate hb]
  rcases ha with rfl | rfl <;> simp [S13]

theorem W123.rep {a n : Nat} (ha : a = 1 ∨ a = 2 ∨ a = 3) : W123 (List.replicate n a) := by
  intro b hb
  rw [List.eq_of_mem_replicate hb]
  rcases ha with rfl | rfl | rfl <;> simp [S123]

theorem W0123.app {u v : List Nat} (hu : W0123 u) (hv : W0123 v) : W0123 (u ++ v) := by
  intro a h
  rcases List.mem_append.1 h with h | h
  · exact hu a h
  · exact hv a h

theorem W0123.nil : W0123 [] := fun _ h => nomatch h

theorem W0123.cons {a : Nat} {u : List Nat} (ha : a < 4) (h : W0123 u) : W0123 (a :: u) := by
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · simp only [S0123, List.mem_cons, List.not_mem_nil]; omega
  · exact h b hb

theorem W0123.rep {a n : Nat} (ha : a < 4) : W0123 (List.replicate n a) := by
  intro b hb
  rw [List.eq_of_mem_replicate hb]
  simp only [S0123, List.mem_cons, List.not_mem_nil]; omega

theorem W13.w0 {u : List Nat} (h : W13 u) : W0123 u := by
  intro a ha
  have := h a ha
  simp [S13] at this
  rcases this with rfl | rfl <;> simp [S0123]

theorem W23.app {u v : List Nat} (hu : W23 u) (hv : W23 v) : W23 (u ++ v) := by
  intro a h
  rcases List.mem_append.1 h with h | h
  · exact hu a h
  · exact hv a h

theorem W23.nil : W23 [] := fun _ h => nomatch h

theorem W23.cons {a : Nat} {u : List Nat} (ha : a = 2 ∨ a = 3) (h : W23 u) : W23 (a :: u) := by
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · rcases ha with rfl | rfl <;> simp [S23]
  · exact h b hb

theorem W23.w {u : List Nat} (h : W23 u) : W123 u := by
  intro a ha
  have := h a ha
  simp [S23] at this
  rcases this with rfl | rfl <;> simp [S123]

theorem W123.w0 {u : List Nat} (h : W123 u) : W0123 u := by
  intro a ha
  have := h a ha
  simp [S123] at this
  rcases this with rfl | rfl | rfl <;> simp [S0123]

/-- A run of `Reach` with a change of state takes at least one step. -/
theorem reach_pos {L : LTM} {c c' : ZC} (h : L.Reach c c') (hq : c.q ≠ c'.q) :
    ∃ n, 0 < n ∧ L.zrun n c = some c' := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_, hn⟩
  cases n with
  | zero => cases hn; exact absurd rfl hq
  | succ n => omega

theorem zconf_pre' (L : LTM) (k : Nat) : ∀ m y, L.zconf (k + m) = some y → ∃ y', L.zconf k = some y' := by
  intro m
  induction m with
  | zero => intro y h; exact ⟨y, h⟩
  | succ m ih =>
    intro y h
    have h' : (L.zconf (k + m)).bind L.zstep = some y := h
    cases e : L.zconf (k + m) with
    | none => rw [e] at h'; cases h'
    | some z => exact ih z e

end ZP.Cry

/-- Normalize the goal of a generated segment check. -/
macro "osimp" : tactic =>
  `(tactic| simp [ZP.dR, ZP.Item.den, List.getD, ZP.map_id_app, ZP.Fn.app, ZP.Cry.map_constF])
