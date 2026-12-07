module

public import ZP.Compile
public import ZP.Cryptid.Bridge

@[expose] public section

/-!
# Beep and boop: from the table to its logical machine

A BBBB machine's output is the number of beeps between consecutive boops. A compilation certificate
puts the table's beep times exactly at the host times `htime K m` of the logical beep times `m`
(`Cert.event`); a second certificate, whose beep field is the boop state, does the same for boops.
`htime` is strictly increasing, so consecutive boops and the beeps between them correspond
(`recur_iff`), and the table pseudoquasihalts iff the logical machine does (`pqh_iff`).
-/

namespace ZP

namespace Cert

variable (K : Cert) (hK : K.OK) (hT : ∀ k, ∃ c, K.L.conf k = some c)

include hK hT in
/-- The table is in its beep state exactly at the host times of the logical beeps. -/
theorem event (k : Nat) : (∃ d, K.T.conf k = some d ∧ d.q = K.T.beep) ↔
    ∃ m, k = htime K m ∧ ∃ c, K.L.conf m = some c ∧ c.q = K.L.beep := by
  constructor
  · rintro ⟨d, hd, hq⟩
    obtain ⟨m, -, h1, h2⟩ := time_interval (htime K) (htime_succ K hK hT) 0 k (Nat.zero_le _)
    obtain ⟨c, hc⟩ := hT m
    obtain ⟨d0, hd0, henc⟩ := sim1 K hK m c hc
    by_cases hkm : k = htime K m
    · subst hkm
      rw [hd0] at hd
      cases hd
      rw [henc.q] at hq
      exact ⟨m, rfl, c, hc, (hK.beep _ (lq_lt K hK hT hc)).1 hq⟩
    · exfalso
      have hgl : htime K (m + 1) = htime K m + glenAt K m := rfl
      rw [show k = htime K m + (k - htime K m) by omega] at hd
      exact between K hK hT m (k - htime K m) (by omega) (by omega) d hd hq
  · rintro ⟨m, rfl, c, hc, hq⟩
    obtain ⟨d, hd, henc⟩ := sim1 K hK m c hc
    exact ⟨d, hd, by rw [henc.q]; exact (hK.beep _ (lq_lt K hK hT hc)).2 hq⟩

end Cert

/-! ## Counting events -/

/-- The number of times strictly between `i` and `j` at which `P` holds. -/
def cntB (P : Nat → Bool) (i j : Nat) : Nat :=
  ((List.range (j - i - 1)).filter fun t => P (i + 1 + t)).length

theorem cntB_succ (P : Nat → Bool) {i j : Nat} (h : i < j) :
    cntB P i (j + 1) = cntB P i j + (if P j then 1 else 0) := by
  unfold cntB
  rw [show j + 1 - i - 1 = (j - i - 1) + 1 by omega, List.range_succ, List.filter_append,
    List.length_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil, show i + 1 + (j - i - 1) = j by omega]
  cases P j <;> rfl

theorem cntB_self (P : Nat → Bool) (i : Nat) : cntB P i (i + 1) = 0 := by
  simp [cntB]

/-- Some count of `B`-events between consecutive `O`-events recurs forever. -/
def Recur (O B : Nat → Bool) : Prop :=
  ∃ v, ∀ N, ∃ i j, N ≤ i ∧ i < j ∧ O i = true ∧ O j = true ∧ (∀ k, i < k → k < j → O k = false) ∧
    cntB B i j = v

section transfer

variable (h : Nat → Nat) (hh : ∀ n, h n < h (n + 1))

include hh in
theorem h_strict {a b : Nat} (hab : a < b) : h a < h b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : a = b
    · subst e; exact hh a
    · exact Nat.lt_trans (ih (by omega)) (hh b)

include hh in
theorem h_ge (n : Nat) : n ≤ h n := by
  induction n with
  | zero => omega
  | succ n ih => have := hh n; omega

include hh in
theorem h_inj {a b : Nat} (e : h a = h b) : a = b := by
  rcases Nat.lt_trichotomy a b with l | l | l
  · have := h_strict h hh l; omega
  · exact l
  · have := h_strict h hh l; omega

variable {PB QB : Nat → Bool} (hb : ∀ k, PB k = true ↔ ∃ m, k = h m ∧ QB m = true)

include hh hb in
theorem cntB_map (a : Nat) : ∀ b, a < b → cntB PB (h a) (h b) = cntB QB a b := by
  have hP : ∀ m t, h m < t → t < h (m + 1) → PB t = false := by
    intro m t h1 h2
    cases e : PB t with
    | false => rfl
    | true =>
      obtain ⟨m', rfl, -⟩ := (hb t).1 e
      rcases Nat.lt_or_ge m' (m + 1) with l | l
      · have : m' ≤ m := by omega
        rcases Nat.lt_or_ge m' m with l' | l'
        · have := h_strict h hh l'; omega
        · have : m' = m := by omega
          subst this; omega
      · rcases Nat.lt_or_ge (m + 1) m' with l' | l'
        · have := h_strict h hh l'; omega
        · have : m' = m + 1 := by omega
          subst this; omega
  have hPQ : ∀ m, PB (h m) = QB m := by
    intro m
    cases e : QB m with
    | true => exact (hb _).2 ⟨m, rfl, e⟩
    | false =>
      cases e' : PB (h m) with
      | false => rfl
      | true =>
        obtain ⟨m', e1, e2⟩ := (hb _).1 e'
        rw [h_inj h hh e1] at e; rw [e] at e2; cases e2
  have inner : ∀ m, h a ≤ h m → ∀ t, h m < t → t ≤ h (m + 1) →
      cntB PB (h a) t = cntB PB (h a) (h m + 1) := by
    intro m hm t h1 h2
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases e : t = h m
      · subst e; rfl
      · rw [cntB_succ PB (by omega), ih (by omega) (by omega), hP m t (by omega) (by omega)]; rfl
  intro b hab
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : a = b
    · subst e
      rw [cntB_self, inner a (Nat.le_refl _) (h (a + 1)) (hh a) (Nat.le_refl _), cntB_self]
    · have hab' : a < b := by omega
      have hle : h a ≤ h b := Nat.le_of_lt (h_strict h hh hab')
      rw [inner b hle (h (b + 1)) (hh b) (Nat.le_refl _), cntB_succ PB (h_strict h hh hab'),
        cntB_succ QB hab', ih hab', hPQ]

variable {PO QO : Nat → Bool} (ho : ∀ k, PO k = true ↔ ∃ m, k = h m ∧ QO m = true)

include hh hb ho in
theorem recur_iff : Recur PO PB ↔ Recur QO QB := by
  have nO : ∀ m, QO m = false → PO (h m) = false := by
    intro m e
    cases e' : PO (h m) with
    | false => rfl
    | true =>
      obtain ⟨m', e1, e2⟩ := (ho _).1 e'
      rw [h_inj h hh e1] at e; rw [e] at e2; cases e2
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, fun N => ?_⟩
    obtain ⟨i, j, hN, hij, hi, hj, hk, hc⟩ := hv (h N)
    obtain ⟨m1, rfl, q1⟩ := (ho i).1 hi
    obtain ⟨m2, rfl, q2⟩ := (ho j).1 hj
    have l12 : m1 < m2 := by
      rcases Nat.lt_or_ge m1 m2 with l | l
      · exact l
      · rcases Nat.lt_or_ge m2 m1 with l' | l'
        · have := h_strict h hh l'; omega
        · have : m1 = m2 := by omega
          subst this; omega
    refine ⟨m1, m2, ?_, l12, q1, q2, fun k h1 h2 => ?_, ?_⟩
    · rcases Nat.lt_or_ge m1 N with l | l
      · have := h_strict h hh l; omega
      · exact l
    · cases e : QO k with
      | false => rfl
      | true =>
        have := hk (h k) (h_strict h hh h1) (h_strict h hh h2)
        rw [(ho _).2 ⟨k, rfl, e⟩] at this; cases this
    · rw [← cntB_map h hh hb m1 m2 l12]; exact hc
  · rintro ⟨v, hv⟩
    refine ⟨v, fun N => ?_⟩
    obtain ⟨m1, m2, hN, l12, q1, q2, hk, hc⟩ := hv N
    refine ⟨h m1, h m2, Nat.le_trans hN (h_ge h hh m1), h_strict h hh l12, (ho _).2 ⟨m1, rfl, q1⟩,
      (ho _).2 ⟨m2, rfl, q2⟩, fun k h1 h2 => ?_, by rw [cntB_map h hh hb m1 m2 l12]; exact hc⟩
    cases e : PO k with
    | false => rfl
    | true =>
      obtain ⟨m, rfl, qm⟩ := (ho _).1 e
      have a1 : m1 < m := by
        rcases Nat.lt_or_ge m1 m with l | l
        · exact l
        · rcases Nat.lt_or_ge m m1 with l' | l'
          · have := h_strict h hh l'; omega
          · have : m = m1 := by omega
            subst this; omega
      have a2 : m < m2 := by
        rcases Nat.lt_or_ge m m2 with l | l
        · exact l
        · rcases Nat.lt_or_ge m2 m with l' | l'
          · have := h_strict h hh l'; omega
          · have : m = m2 := by omega
            subst this; omega
      rw [hk m a1 a2] at qm; cases qm

end transfer

end ZP
