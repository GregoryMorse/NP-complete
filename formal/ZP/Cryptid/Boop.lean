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

/-! ## Rounds

A run cut into rounds at the strictly increasing times `τ n`: a round either has no boop and no
beep, or one boop at `β n` with `v` beeps before it in the round and none after. Then some count
recurs forever iff some round output recurs forever. -/

/-- The number of `k ∈ [a, a + n)` with `P k`. -/
def cntI (P : Nat → Bool) (a n : Nat) : Nat := ((List.range n).filter fun j => P (a + j)).length

theorem cntI_succ (P : Nat → Bool) (a n : Nat) :
    cntI P a (n + 1) = cntI P a n + (if P (a + n) then 1 else 0) := by
  unfold cntI
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]
  cases P (a + n) <;> rfl

theorem cntI_add (P : Nat → Bool) (a k : Nat) : ∀ l, cntI P a (k + l) = cntI P a k + cntI P (a + k) l
  | 0 => rfl
  | l + 1 => by
    rw [← Nat.add_assoc, cntI_succ, cntI_add P a k l, cntI_succ, Nat.add_assoc a k l, Nat.add_assoc]

theorem cntI_zero (P : Nat → Bool) (a : Nat) : ∀ n, (∀ j, j < n → P (a + j) = false) → cntI P a n = 0
  | 0, _ => rfl
  | n + 1, h => by rw [cntI_succ, cntI_zero P a n (fun j hj => h j (by omega)), h n (by omega)]; rfl

section rounds

variable {PO PB : Nat → Bool} (τ β : Nat → Nat) (o : Nat → Option Nat)
  (hτ : ∀ n, τ n < τ (n + 1))
  (h0 : ∀ t, t < τ 0 → PO t = false)
  (hn : ∀ n, o n = none → ∀ t, τ n ≤ t → t < τ (n + 1) → PO t = false ∧ PB t = false)
  (hs : ∀ n v, o n = some v → τ n ≤ β n ∧ β n < τ (n + 1) ∧ PO (β n) = true ∧
    (∀ t, τ n ≤ t → t < τ (n + 1) → t ≠ β n → PO t = false) ∧
    (∀ t, β n ≤ t → t < τ (n + 1) → PB t = false) ∧ cntI PB (τ n) (β n - τ n) = v)

include hτ h0 hn hs in
theorem rounds_recur : Recur PO PB ↔ ∃ v, ∀ N, ∃ n, N ≤ n ∧ o n = some v := by
  have mono : ∀ m n, m ≤ n → τ m ≤ τ n := fun m n h =>
    (Nat.eq_or_lt_of_le h).elim (fun e => e ▸ Nat.le_refl _) (fun l => Nat.le_of_lt (h_strict τ hτ l))
  have lt_of : ∀ m n, τ m < τ (n + 1) → m ≤ n := fun m n h =>
    Classical.byContradiction fun c => absurd (mono (n + 1) m (by omega)) (by omega)
  have rnd : ∀ t, τ 0 ≤ t → ∃ n, τ n ≤ t ∧ t < τ (n + 1) := by
    intro t ht
    have : ∀ k, t < τ k → ∃ n, τ n ≤ t ∧ t < τ (n + 1) := by
      intro k
      induction k with
      | zero => intro h; omega
      | succ k ih =>
        intro h
        by_cases l : t < τ k
        · exact ih l
        · exact ⟨k, by omega, h⟩
    exact this (t + 1) (by have := h_ge τ hτ (t + 1); omega)
  have boop : ∀ t, PO t = true → ∃ n v, o n = some v ∧ t = β n := by
    intro t ht
    by_cases l : t < τ 0
    · rw [h0 t l] at ht; cases ht
    obtain ⟨n, h1, h2⟩ := rnd t (by omega)
    cases e : o n with
    | none => rw [(hn n e t h1 h2).1] at ht; cases ht
    | some v =>
      refine ⟨n, v, e, Classical.byContradiction fun c => ?_⟩
      rw [(hs n v e).2.2.2.1 t h1 h2 c] at ht; cases ht
  have between : ∀ n1 n2 w v, n1 < n2 → o n1 = some w → o n2 = some v →
      (∀ k, n1 < k → k < n2 → o k = none) →
      (∀ t, β n1 < t → t < β n2 → PO t = false) ∧ cntB PB (β n1) (β n2) = v := by
    intro n1 n2 w v l12 o1 o2 hb
    obtain ⟨a1, a2, -, a4, a5, -⟩ := hs n1 w o1
    obtain ⟨b1, b2, -, b4, -, b6⟩ := hs n2 v o2
    have m12 := mono (n1 + 1) n2 l12
    have mid : ∀ t, τ (n1 + 1) ≤ t → t < τ n2 → PO t = false ∧ PB t = false := by
      intro t h1 h2
      obtain ⟨k, k1, k2⟩ := rnd t (by have := mono 0 (n1 + 1) (by omega); omega)
      have e1 := lt_of (n1 + 1) k (by omega)
      have e2 : k < n2 := Classical.byContradiction fun c => absurd (mono n2 k (by omega)) (by omega)
      exact hn k (hb k (by omega) e2) t k1 k2
    refine ⟨fun t h1 h2 => ?_, ?_⟩
    · by_cases l1 : t < τ (n1 + 1)
      · exact a4 t (by omega) l1 (by omega)
      by_cases l2 : t < τ n2
      · exact (mid t (by omega) l2).1
      · exact b4 t (by omega) (by omega) (by omega)
    · show cntI PB (β n1 + 1) (β n2 - β n1 - 1) = v
      rw [show β n2 - β n1 - 1 = (τ n2 - β n1 - 1) + (β n2 - τ n2) by omega, cntI_add,
        cntI_zero PB _ _ (fun j hj => ?_), Nat.zero_add,
        show β n1 + 1 + (τ n2 - β n1 - 1) = τ n2 by omega, b6]
      by_cases l1 : β n1 + 1 + j < τ (n1 + 1)
      · exact a5 _ (by omega) l1
      · exact (mid _ (by omega) (by omega)).2
  have consec : ∀ i j, PO i = true → PO j = true → i < j → (∀ t, i < t → t < j → PO t = false) →
      ∃ n1 n2 w v, n1 < n2 ∧ o n1 = some w ∧ o n2 = some v ∧ i = β n1 ∧ j = β n2 ∧
        ∀ k, n1 < k → k < n2 → o k = none := by
    intro i j hi hj hij hk
    obtain ⟨n1, w, o1, rfl⟩ := boop i hi
    obtain ⟨n2, v, o2, rfl⟩ := boop j hj
    obtain ⟨a1, a2, -⟩ := hs n1 w o1
    obtain ⟨b1, b2, -⟩ := hs n2 v o2
    have l12 : n1 < n2 := by
      rcases Nat.lt_trichotomy n1 n2 with l | l | l
      · exact l
      · subst l; omega
      · have := mono (n2 + 1) n1 l; omega
    refine ⟨n1, n2, w, v, l12, o1, o2, rfl, rfl, fun k k1 k2 => ?_⟩
    cases e : o k with
    | none => rfl
    | some u =>
      obtain ⟨c1, c2, c3, -⟩ := hs k u e
      have := mono (n1 + 1) k k1
      have := mono (k + 1) n2 k2
      rw [hk (β k) (by omega) (by omega)] at c3; cases c3
  have last : ∀ n0 d, (∃ w, o n0 = some w) → ∃ n1, n0 ≤ n1 ∧ n1 ≤ n0 + d ∧ (∃ w, o n1 = some w) ∧
      ∀ k, n1 < k → k ≤ n0 + d → o k = none := by
    intro n0 d h
    induction d with
    | zero => exact ⟨n0, Nat.le_refl _, by omega, h, fun k h1 h2 => absurd h2 (by omega)⟩
    | succ d ih =>
      cases e : o (n0 + d + 1) with
      | some w => exact ⟨n0 + d + 1, by omega, by omega, ⟨w, e⟩, fun k h1 h2 => absurd h2 (by omega)⟩
      | none =>
        obtain ⟨n1, a1, a2, a3, a4⟩ := ih
        refine ⟨n1, a1, by omega, a3, fun k h1 h2 => ?_⟩
        by_cases l : k ≤ n0 + d
        · exact a4 k h1 l
        · rw [show k = n0 + d + 1 by omega]; exact e
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, fun M => ?_⟩
    obtain ⟨i, j, hN, hij, hi, hj, hk, hc⟩ := hv (τ M)
    obtain ⟨n1, n2, w, u, l12, o1, o2, rfl, rfl, hb⟩ := consec i j hi hj hij hk
    rw [(between n1 n2 w u l12 o1 o2 hb).2] at hc
    subst hc
    have := (hs n1 w o1).2.1
    exact ⟨n2, by have := lt_of M n1 (by omega); omega, o2⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, fun N => ?_⟩
    obtain ⟨n0, a0, o0⟩ := hv N
    obtain ⟨n2, a2, o2⟩ := hv (n0 + 1)
    obtain ⟨n1, b1, b2, ⟨w, o1⟩, hb⟩ := last n0 (n2 - 1 - n0) ⟨v, o0⟩
    have l12 : n1 < n2 := by omega
    obtain ⟨hp, hcnt⟩ := between n1 n2 w v l12 o1 o2 (fun k h1 h2 => hb k h1 (by omega))
    obtain ⟨c1, c2, c3, -⟩ := hs n1 w o1
    obtain ⟨d1, d2, d3, -⟩ := hs n2 v o2
    have := h_ge τ hτ n1
    have := mono (n1 + 1) n2 l12
    exact ⟨β n1, β n2, by omega, by omega, c3, d3, hp, hcnt⟩

end rounds

end ZP
