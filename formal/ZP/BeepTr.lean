module

public import ZP.Compile

@[expose] public section

/-!
# Beep transitions

A beep-state machine beeps whenever it is in its beep state; a beep-transition machine beeps whenever
it runs one marked instruction (state `q` reading `b`, `ZP.QuasihaltsAt`). Three table facts turn the
first into the second without looking at what the machine computes:

* `quasihaltsAt_of_halt`: the beep state's other instruction is a halt. Mark the defined one: the
  beeps are the same, except perhaps a last visit that halts.
* `quasihaltsAt_of_entry`: one instruction enters the beep state. Mark it: every beep comes one step
  earlier.
* `quasihaltsAt_refine`: a smaller table that agrees with the machine on every instruction it runs (a
  state merge filling unused instructions) runs in lockstep with it while it does not halt.
-/

namespace ZP

/-- The machine is in state `q` reading `b` at step `k`. -/
def TM.ExecAt (M : TM) (q : Nat) (b : Bool) (k : Nat) : Prop :=
  ∃ c, M.conf k = some c ∧ c.q = q ∧ c.tape c.head = b

theorem quasihaltsAt_iff (M : TM) (q : Nat) (b : Bool) :
    QuasihaltsAt M q b ↔ ∃ N, ∀ k, N ≤ k → ¬ M.ExecAt q b k :=
  ⟨fun ⟨N, h⟩ => ⟨N, fun k hk ⟨c, hc, h1, h2⟩ => h k hk c hc ⟨h1, h2⟩⟩,
   fun ⟨N, h⟩ => ⟨N, fun k hk c hc ⟨h1, h2⟩ => h k hk ⟨c, hc, h1, h2⟩⟩⟩

theorem TM.step_none_iff (M : TM) (c : Conf) : M.step c = none ↔ M.act c.q (c.tape c.head) = none := by
  rw [TM.step_eq]; cases M.act c.q (c.tape c.head) <;> simp

theorem TM.step_q {M : TM} {c c' : Conf} (h : M.step c = some c') :
    ∃ a, M.act c.q (c.tape c.head) = some a ∧ c'.q = a.1 := by
  rw [TM.step_eq] at h
  cases e : M.act c.q (c.tape c.head) with
  | none => rw [e] at h; cases h
  | some a => rw [e] at h; cases h; exact ⟨a, rfl, rfl⟩

theorem TM.step_of_act {M : TM} {c : Conf} {a : Nat × Nat × Nat}
    (h : M.act c.q (c.tape c.head) = some a) : ∃ c', M.step c = some c' ∧ c'.q = a.1 := by
  rw [TM.step_eq, h]; exact ⟨_, rfl, rfl⟩

theorem TM.conf_none_le {M : TM} {k0 k : Nat} (h : M.conf k0 = none) (hk : k0 ≤ k) : M.conf k = none := by
  rw [show k = k0 + (k - k0) by omega, TM.conf_add, h]; rfl

/-! ## The beep state's other instruction halts -/

/-- With the beep state's instruction on `!b` a halt, quasihalting with the beep on instruction
`(beep, b)` is quasihalting in the beep-state sense. -/
theorem quasihaltsAt_of_halt (M : TM) (b : Bool) (h : M.act M.beep (!b) = none) :
    QuasihaltsAt M M.beep b ↔ Quasihalts M := by
  constructor
  · rintro ⟨N, hN⟩
    by_cases hh : ∃ k0, M.conf k0 = none
    · obtain ⟨k0, hk0⟩ := hh
      refine ⟨N + k0, fun k hk c hc => ?_⟩
      rw [TM.conf_none_le hk0 (by omega)] at hc; cases hc
    · refine ⟨N, fun k hk c hc hq => ?_⟩
      cases e : c.tape c.head
      · cases b with
        | false => exact hN k hk c hc ⟨hq, e⟩
        | true =>
          have hs : M.step c = none := (TM.step_none_iff M c).2 (by rw [hq, e]; exact h)
          exact hh ⟨k + 1, show (M.conf k).bind M.step = none by rw [hc]; exact hs⟩
      · cases b with
        | true => exact hN k hk c hc ⟨hq, e⟩
        | false =>
          have hs : M.step c = none := (TM.step_none_iff M c).2 (by rw [hq, e]; exact h)
          exact hh ⟨k + 1, show (M.conf k).bind M.step = none by rw [hc]; exact hs⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun k hk c hc ⟨h1, _⟩ => hN k hk c hc h1⟩

/-! ## One instruction enters the beep state -/

/-- Exactly the instruction `(qi, bi)` goes to state `p`. -/
def Entry (M : TM) (p qi : Nat) (bi : Bool) : Prop :=
  ∀ q b, (∃ a, M.act q b = some a ∧ a.1 = p) ↔ (q = qi ∧ b = bi)

/-- The checkable form of `Entry`. -/
def entryB (M : TM) (p qi : Nat) (bi : Bool) : Bool :=
  decide (qi < M.table.length) &&
  (List.range M.table.length).all fun q => [false, true].all fun b =>
    (match M.act q b with
     | some a => decide (a.1 = p)
     | none => false) == (decide (q = qi) && (b == bi))

theorem act_lt {M : TM} {q : Nat} {b : Bool} {a : Nat × Nat × Nat} (h : M.act q b = some a) :
    q < M.table.length := by
  unfold TM.act at h
  cases e : M.table[q]? with
  | none => rw [e] at h; cases h
  | some r => exact (List.getElem?_eq_some_iff.1 e).1

theorem entryB_spec {M : TM} {p qi : Nat} {bi : Bool} (h : entryB M p qi bi = true) : Entry M p qi bi := by
  unfold entryB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hl, h⟩ := h
  have hl : qi < M.table.length := of_decide_eq_true hl
  have key : ∀ q b, q < M.table.length → ((match M.act q b with
      | some a => decide (a.1 = p)
      | none => false) = (decide (q = qi) && (b == bi))) := by
    intro q b hq
    have := h q (List.mem_range.2 hq)
    rw [List.all_eq_true] at this
    have := this b (by cases b <;> simp)
    exact beq_iff_eq.1 this
  intro q b
  by_cases hq : q < M.table.length
  · have k := key q b hq
    constructor
    · rintro ⟨a, ha, h1⟩
      rw [ha] at k
      simp only [h1, decide_true] at k
      have := k.symm
      rw [Bool.and_eq_true] at this
      exact ⟨of_decide_eq_true this.1, beq_iff_eq.1 this.2⟩
    · rintro ⟨rfl, rfl⟩
      simp only [decide_true, beq_self_eq_true, Bool.and_self] at k
      cases e : M.act q b with
      | none => rw [e] at k; cases k
      | some a => rw [e] at k; exact ⟨a, rfl, of_decide_eq_true k⟩
  · constructor
    · rintro ⟨a, ha, -⟩; exact absurd (act_lt ha) hq
    · rintro ⟨rfl, -⟩; exact absurd hl hq

/-- With one entry, the machine is in state `p` at step `k + 1` iff it runs the entry at step `k`. -/
theorem entry_step {M : TM} {p qi : Nat} {bi : Bool} (h : Entry M p qi bi) (k : Nat) :
    (∃ c, M.conf (k + 1) = some c ∧ c.q = p) ↔ M.ExecAt qi bi k := by
  constructor
  · rintro ⟨c, hc, hq⟩
    have hc' : (M.conf k).bind M.step = some c := hc
    cases e : M.conf k with
    | none => rw [e] at hc'; cases hc'
    | some d =>
      rw [e] at hc'
      obtain ⟨a, ha, h1⟩ := TM.step_q hc'
      obtain ⟨e1, e2⟩ := (h _ _).1 ⟨a, ha, h1 ▸ hq⟩
      exact ⟨d, e, e1, e2⟩
  · rintro ⟨d, hd, h1, h2⟩
    obtain ⟨a, ha, ha1⟩ := (h qi bi).2 ⟨rfl, rfl⟩
    obtain ⟨c, hc, hcq⟩ := TM.step_of_act (c := d) (by rw [h1, h2]; exact ha)
    exact ⟨c, show (M.conf k).bind M.step = some c by rw [hd]; exact hc, hcq.trans ha1⟩

/-- With one instruction `(qi, bi)` entering the beep state, quasihalting with the beep on that
instruction is quasihalting in the beep-state sense. -/
theorem quasihaltsAt_of_entry (M : TM) (qi : Nat) (bi : Bool) (h : Entry M M.beep qi bi) :
    QuasihaltsAt M qi bi ↔ Quasihalts M := by
  rw [quasihaltsAt_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N + 1, fun k hk c hc hq => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact hN j (by omega) ((entry_step h j).1 ⟨c, hc, hq⟩)
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k hk hx => ?_⟩
    obtain ⟨c, hc, hq⟩ := (entry_step h k).2 hx
    exact hN (k + 1) (by omega) c hc hq

/-! ## A merged table -/

/-- The table `M'` does what `M` does on every defined instruction, with states renamed by `f`. -/
def Refines (M M' : TM) (f : Nat → Nat) : Prop :=
  f 0 = 0 ∧ ∀ q b a, M.act q b = some a → M'.act (f q) b = some (f a.1, a.2.1, a.2.2)

/-- The checkable form of `Refines`. -/
def refinesB (M M' : TM) (f : Nat → Nat) : Bool :=
  decide (f 0 = 0) && (List.range M.table.length).all fun q => [false, true].all fun b =>
    match M.act q b with
    | some a => M'.act (f q) b == some (f a.1, a.2.1, a.2.2)
    | none => true

theorem refinesB_spec {M M' : TM} {f : Nat → Nat} (h : refinesB M M' f = true) : Refines M M' f := by
  unfold refinesB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨of_decide_eq_true h.1, fun q b a ha => ?_⟩
  have := h.2 q (List.mem_range.2 (act_lt ha))
  rw [List.all_eq_true] at this
  have := this b (by cases b <;> simp)
  rw [ha] at this
  exact beq_iff_eq.1 this

def Conf.ren (f : Nat → Nat) (c : Conf) : Conf := ⟨f c.q, c.tape, c.head⟩

/-- While `M` runs, `M'` runs the renamed configurations. -/
theorem refine_conf {M M' : TM} {f : Nat → Nat} (h : Refines M M' f) :
    ∀ k c, M.conf k = some c → M'.conf k = some (c.ren f)
  | 0, c, hc => by cases hc; simp [TM.conf, Conf.ren, h.1]
  | k + 1, c, hc => by
    have hc' : (M.conf k).bind M.step = some c := hc
    cases e : M.conf k with
    | none => rw [e] at hc'; cases hc'
    | some d =>
      rw [e] at hc'
      replace hc' : M.step d = some c := hc'
      have ih := refine_conf h k d e
      show (M'.conf k).bind M'.step = _
      rw [ih]
      rw [TM.step_eq] at hc'
      cases ea : M.act d.q (d.tape d.head) with
      | none => rw [ea] at hc'; cases hc'
      | some a =>
        rw [ea] at hc'; cases hc'
        show M'.step (d.ren f) = _
        rw [TM.step_eq, show (d.ren f).q = f d.q from rfl, show (d.ren f).tape = d.tape from rfl,
          show (d.ren f).head = d.head from rfl, h.2 _ _ _ ea]
        rfl

/-- A machine that never halts. -/
def NeverHalts (M : TM) : Prop := ∀ k, ∃ c, M.conf k = some c

/-- The renamed run never halts either. -/
theorem refine_total {M M' : TM} {f : Nat → Nat} (h : Refines M M' f) (hT : NeverHalts M) : NeverHalts M' :=
  fun k => let ⟨c, hc⟩ := hT k; ⟨_, refine_conf h k c hc⟩

/-- An instruction of `M'` is run exactly when `M` runs its preimage, if no other state merged into it
has the instruction defined. -/
theorem refine_exec {M M' : TM} {f : Nat → Nat} (h : Refines M M' f) (hT : NeverHalts M) {qi : Nat}
    {bi : Bool} (hu : ∀ q, f q = f qi → q ≠ qi → M.act q bi = none) (k : Nat) :
    M'.ExecAt (f qi) bi k ↔ M.ExecAt qi bi k := by
  obtain ⟨c, hc⟩ := hT k
  have hc' := refine_conf h k c hc
  constructor
  · rintro ⟨c', e, h1, h2⟩
    rw [hc'] at e; cases e
    change f c.q = f qi at h1
    change c.tape c.head = bi at h2
    refine ⟨c, hc, Classical.byContradiction fun hne => ?_, h2⟩
    have hs : M.step c = none := (TM.step_none_iff M c).2 (by rw [h2]; exact hu c.q h1 hne)
    obtain ⟨d, hd⟩ := hT (k + 1)
    have : (M.conf k).bind M.step = some d := hd
    rw [hc] at this
    replace this : M.step c = some d := this
    rw [hs] at this; cases this
  · rintro ⟨c', e, h1, h2⟩
    rw [hc] at e; cases e
    exact ⟨_, hc', by rw [← h1]; rfl, h2⟩

/-- The checkable form of the side condition of `refine_exec`. -/
def aloneB (M : TM) (f : Nat → Nat) (qi : Nat) (bi : Bool) : Bool :=
  (List.range M.table.length).all fun q =>
    !(decide (f q = f qi) && !decide (q = qi)) || (M.act q bi).isNone

theorem aloneB_spec {M : TM} {f : Nat → Nat} {qi : Nat} {bi : Bool} (h : aloneB M f qi bi = true) :
    ∀ q, f q = f qi → q ≠ qi → M.act q bi = none := by
  intro q h1 h2
  cases e : M.act q bi with
  | none => rfl
  | some a =>
    have := List.all_eq_true.1 h q (List.mem_range.2 (act_lt e))
    simp [h1, h2, e] at this

theorem quasihaltsAt_refine {M M' : TM} {f : Nat → Nat} (h : Refines M M' f) (hT : NeverHalts M)
    {qi : Nat} {bi : Bool} (hu : ∀ q, f q = f qi → q ≠ qi → M.act q bi = none) :
    QuasihaltsAt M' (f qi) bi ↔ QuasihaltsAt M qi bi := by
  rw [quasihaltsAt_iff, quasihaltsAt_iff]
  simp only [refine_exec h hT hu]

end ZP
