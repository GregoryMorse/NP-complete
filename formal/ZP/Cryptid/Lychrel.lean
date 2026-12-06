module

public import ZP.Cryptid.LychrelSeg
public import ZP.Cryptid.CertLychrel
public import ZP.Cryptid.Bridge

@[expose] public section

/-!
# The 196 machine runs forever iff 196 is a Lychrel number

`lychrelLogic` (`cryptids/lychrel.py`) keeps the number `x` twice: `S`, its digits least significant
first, and `P`, the same digits reversed; digit `d` is the block `1^(d+1) M`. A round compares `P`
with `S` (halting at `(CQm, M)` iff they agree), then adds them digit by digit, copying each new digit
to the left end, so that the next round holds `x + rev x`. The segments are `ZP/Cryptid/LychrelSeg.lean`
(`formal/scripts/gen_lychrel.py`); here they are put together by inductions over blocks and units.
-/

namespace ZP.Lyc

/-! ## Encodings -/

def blkU (d : Nat) : List Nat := List.replicate (d + 1) 3 ++ [1]
def blkZ (d : Nat) : List Nat := List.replicate (d + 1) 2 ++ [1]

def catB (f : Nat → List Nat) : List Nat → List Nat
  | [] => []
  | d :: ds => f d ++ catB f ds

abbrev enc : List Nat → List Nat := catB blkU
abbrev encZ : List Nat → List Nat := catB blkZ

theorem catB_append (f : Nat → List Nat) (a b : List Nat) : catB f (a ++ b) = catB f a ++ catB f b := by
  induction a with
  | nil => rfl
  | cons d a ih => simp [catB, ih, List.append_assoc]

theorem enc_append (a b : List Nat) : enc (a ++ b) = enc a ++ enc b := catB_append _ _ _
theorem encZ_append (a b : List Nat) : encZ (a ++ b) = encZ a ++ encZ b := catB_append _ _ _
theorem enc_cons (d : Nat) (ds : List Nat) : enc (d :: ds) = blkU d ++ enc ds := rfl
theorem encZ_cons (d : Nat) (ds : List Nat) : encZ (d :: ds) = blkZ d ++ encZ ds := rfl
theorem enc_nil : enc [] = [] := rfl
theorem encZ_nil : encZ [] = [] := rfl

theorem catB_nil (f : Nat → List Nat) : catB f [] = [] := rfl
theorem catB_cons (f : Nat → List Nat) (d : Nat) (ds : List Nat) : catB f (d :: ds) = f d ++ catB f ds := rfl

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

theorem W13_enc (ds : List Nat) : W13 (enc ds) := by
  induction ds with
  | nil => exact W13.nil
  | cons d ds ih => exact W13.app (W13.app (W13.rep (by simp)) (W13.cons (by simp) W13.nil)) ih

theorem W12_encZ (ds : List Nat) : W12 (encZ ds) := by
  induction ds with
  | nil => intro _ h; nomatch h
  | cons d ds ih =>
    intro a h
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · rw [List.eq_of_mem_replicate h]; simp [S12]
      · simp at h; subst h; simp [S12]
    · exact ih a h

/-- A digit list's encoding with a leading `M` is something ending in `M`. -/
theorem shiftM (W : List Nat) : ∃ V, W13 V ∧ 1 :: enc W = V ++ [1] := by
  induction W with
  | nil => exact ⟨[], W13.nil, rfl⟩
  | cons d W ih =>
    obtain ⟨V, hV, e⟩ := ih
    refine ⟨1 :: List.replicate (d + 1) 3 ++ V, W13.cons (by simp) (W13.app (W13.rep (by simp)) hV), ?_⟩
    show 1 :: (blkU d ++ enc W) = _
    simp only [blkU, List.append_assoc, List.cons_append, List.nil_append]
    rw [e]

/-- A nonempty digit list's encoding ends in `M`. -/
theorem encSnoc {zs : List Nat} (h : zs ≠ []) : ∃ V, W13 V ∧ enc zs = V ++ [1] := by
  obtain ⟨zs', z, rfl⟩ : ∃ zs' z, zs = zs' ++ [z] :=
    ⟨zs.dropLast, zs.getLast h, (List.dropLast_concat_getLast h).symm⟩
  refine ⟨enc zs' ++ List.replicate (z + 1) 3, W13.app (W13_enc _) (W13.rep (by simp)), ?_⟩
  simp [catB_append, catB, blkU, List.append_assoc]

/-! ## Walks over blocks -/

section Walk
variable {q : Nat} (f g : Nat → List Nat) (hf : ∀ d, W123 (f d)) (hg : ∀ d, W123 (g d))

include hf in
theorem W123_catB : ∀ ds, W123 (catB f ds)
  | [] => W123.nil
  | d :: ds => W123.app (hf d) (W123_catB ds)

include hf in
theorem walkR (h : ∀ d A R, W123 A → W123 R → LL.Reach (hdR q A (f d ++ R)) (hdR q (A ++ f d) R)) :
    ∀ ds A R, W123 A → W123 R → LL.Reach (hdR q A (catB f ds ++ R)) (hdR q (A ++ catB f ds) R) := by
  intro ds
  induction ds with
  | nil => intro A R _ _; simpa [catB] using LTM.Reach.refl LL _
  | cons d ds ih =>
    intro A R hA hR
    have h1 := h d A (catB f ds ++ R) hA (W123.app (W123_catB f hf ds) hR)
    have h2 := ih (A ++ f d) R (W123.app hA (hf d)) hR
    simp only [catB, List.append_assoc] at h1 h2 ⊢
    exact h1.trans h2

include hf hg in
theorem walkL (h : ∀ d A R, W123 A → W123 R → LL.Reach (hd q (A ++ f d) R) (hd q A (g d ++ R))) :
    ∀ ds A R, W123 A → W123 R → LL.Reach (hd q (A ++ catB f ds) R) (hd q A (catB g ds ++ R)) := by
  intro ds
  induction ds with
  | nil => intro A R _ _; simpa [catB] using LTM.Reach.refl LL _
  | cons d ds ih =>
    intro A R hA hR
    have h1 := ih (A ++ f d) R (W123.app hA (hf d)) hR
    have h2 := h d A (catB g ds ++ R) hA (W123.app (W123_catB g hg ds) hR)
    simp only [catB, List.append_assoc] at h1 h2 ⊢
    exact h1.trans h2

end Walk

theorem W123_blkU (d : Nat) : W123 (blkU d) := W123.app (W123.rep (by decide)) (W123.cons (by decide) W123.nil)
theorem W123_blkZ (d : Nat) : W123 (blkZ d) := W123.app (W123.rep (by decide)) (W123.cons (by decide) W123.nil)

/-- Symbol-set side conditions. -/
macro "wt" : tactic => `(tactic| repeat (first
  | exact W123.nil | assumption | exact W13.w (W13_enc _) | exact W12.w (W12_encZ _)
  | exact W13.w ‹_› | exact W12.w ‹_› | exact W123.rep (by decide)
  | refine W123.app ?_ ?_ | refine W123.cons (by decide) ?_))

/-- List normal form. -/
macro "lnorm" : tactic => `(tactic| simp only [blkU, blkZ, catB_cons, catB_nil, enc_cons, enc_nil, encZ_cons, encZ_nil,
  enc_append, encZ_append, List.append_assoc,
  List.cons_append, List.nil_append, List.append_nil, List.singleton_append, List.replicate_succ,
  List.replicate_zero, rep_one, List.reverse_nil, rep_cons_comm] at *)

theorem cqmWalk : ∀ ds A R, W123 A → W123 R →
    LL.Reach (hdR QLychrel.«CQm» A (encZ ds ++ R)) (hdR QLychrel.«CQm» (A ++ encZ ds) R) :=
  walkR blkZ W123_blkZ fun d A R hA hR => by have := cqmZ A R d hA hR; lnorm; exact this

theorem xnmWalk : ∀ ds A R, W123 A → W123 R →
    LL.Reach (hdR QLychrel.«XNm» A (enc ds ++ R)) (hdR QLychrel.«XNm» (A ++ enc ds) R) :=
  walkR blkU W123_blkU fun d A R hA hR => by have := xnmU A R d hA hR; lnorm; exact this

theorem xamWalk : ∀ ds A R, W123 A → W123 R →
    LL.Reach (hdR QLychrel.«XAm» A (enc ds ++ R)) (hdR QLychrel.«XAm» (A ++ enc ds) R) :=
  walkR blkU W123_blkU fun d A R hA hR => by have := xamU A R d hA hR; lnorm; exact this

theorem rsWalk : ∀ ds A R, W123 A → W123 R →
    LL.Reach (hd QLychrel.«RS» (A ++ encZ ds) R) (hd QLychrel.«RS» A (enc ds ++ R)) :=
  walkL blkZ blkU W123_blkZ W123_blkU fun d A R hA hR => by have := rsZ A R d hA hR; lnorm; exact this

theorem tslWalk : ∀ ds A R, W123 A → W123 R →
    LL.Reach (hd QLychrel.«TSL» (A ++ enc ds) R) (hd QLychrel.«TSL» A (enc ds ++ R)) :=
  walkL blkU blkU W123_blkU W123_blkU fun d A R hA hR => by have := tslU A R d hA hR; lnorm; exact this

/-! ## The compare pass -/

/-- A round starts: `P`, `S` and the garbage `M^(g+1)`. -/
def cqS (P S : List Nat) (g : Nat) : ZC :=
  hdR QLychrel.«CQ» [2] (1 :: (enc P ++ 1 :: (List.replicate g 1 ++ enc S)))

/-- Compare, at a block: the blocks of `Pd` matched. -/
def cmpB (Pd P S : List Nat) (g : Nat) : ZC :=
  hdR QLychrel.«CQm» [2, 1] (encZ Pd ++ (enc P ++ 1 :: (List.replicate g 1 ++ (encZ Pd ++ enc S))))

/-- Compare, inside the blocks `P_j`, `S_j`: `k` units of each matched, `a + 1` and `b + 1` left. -/
def cmpC (Pd Pr Sr : List Nat) (k a b g : Nat) : ZC :=
  hdR QLychrel.«CQm» [2, 1] (encZ Pd ++ (List.replicate k 2 ++ (List.replicate (a + 1) 3 ++ 1 :: (enc Pr ++
    1 :: (List.replicate g 1 ++ (encZ Pd ++ (List.replicate k 2 ++ (List.replicate (b + 1) 3 ++ 1 :: enc Sr))))))))

/-- A digit round, at digit `j`: the new digits `zs` (copied at the left, in place at the right), the
digits `Pd` of `P` done, the rest `P`, `S`, the carry `c`, the garbage `M^(g+1)`. -/
def afS (zs Pd P S : List Nat) (c g : Nat) : ZC :=
  hdR QLychrel.«AU» (enc zs.reverse ++ 2 :: 1 :: encZ Pd)
    (enc P ++ 1 :: (List.replicate g 1 ++ (enc S ++ (enc zs ++ List.replicate c 3))))

/-- Mark unit `k` of `P_j` and walk to the garbage. -/
theorem markN (Pd Pr R : List Nat) (k u : Nat) (hR : W123 R) :
    LL.Reach (hdR QLychrel.«CQm» [2, 1] (encZ Pd ++ (List.replicate k 2 ++ (List.replicate (u + 2) 3 ++
        1 :: (enc Pr ++ R)))))
      (hdR QLychrel.«XNm» ([2, 1] ++ encZ Pd ++ List.replicate (k + 1) 2 ++ List.replicate (u + 1) 3 ++ [1] ++ enc Pr) R) := by
  refine (cqmWalk Pd [2, 1] _ (by wt) (by wt)).trans ?_
  refine LTM.Reach.trans (c' := hdR QLychrel.«XNm» ([2, 1] ++ encZ Pd ++ List.replicate (k + 1) 2 ++
    List.replicate (u + 1) 3 ++ [1]) (enc Pr ++ R)) ?_ ?_
  · cases k with
    | zero => have := mk0N ([2, 1] ++ encZ Pd) (enc Pr ++ R) u (by wt) (by wt); lnorm; exact this
    | succ k => have := mkSN ([2, 1] ++ encZ Pd) (enc Pr ++ R) k u (by wt) (by wt); lnorm; exact this
  · have := xnmWalk Pr ([2, 1] ++ encZ Pd ++ List.replicate (k + 1) 2 ++ List.replicate (u + 1) 3 ++ [1]) R
      (by wt) hR
    lnorm; exact this

theorem markA (Pd Pr R : List Nat) (k : Nat) (hR : W123 R) :
    LL.Reach (hdR QLychrel.«CQm» [2, 1] (encZ Pd ++ (List.replicate k 2 ++ ([3] ++
        1 :: (enc Pr ++ R)))))
      (hdR QLychrel.«XAm» ([2, 1] ++ encZ Pd ++ List.replicate (k + 1) 2 ++ [1] ++ enc Pr) R) := by
  refine (cqmWalk Pd [2, 1] _ (by wt) (by wt)).trans ?_
  refine LTM.Reach.trans (c' := hdR QLychrel.«XAm» ([2, 1] ++ encZ Pd ++ List.replicate (k + 1) 2 ++ [1])
    (enc Pr ++ R)) ?_ ?_
  · cases k with
    | zero => have := mk0A ([2, 1] ++ encZ Pd) (enc Pr ++ R) (by wt) (by wt); lnorm; exact this
    | succ k => have := mkSA ([2, 1] ++ encZ Pd) (enc Pr ++ R) k (by wt) (by wt); lnorm; exact this
  · have := xamWalk Pr ([2, 1] ++ encZ Pd ++ List.replicate (k + 1) 2 ++ [1]) R (by wt) hR
    lnorm; exact this

theorem stepNN (Pd Pr Sr : List Nat) (k u v g : Nat) :
    LL.Reach (cmpC Pd Pr Sr k (u + 1) (v + 1) g) (cmpC Pd Pr Sr (k + 1) u v g) := by
  have h1 := markN Pd Pr (1 :: (List.replicate g 1 ++ (encZ Pd ++ (List.replicate k 2 ++
    (List.replicate (v + 2) 3 ++ 1 :: enc Sr))))) k u (by wt)
  have h2 := cmpNN (encZ Pd) (enc Pr) (enc Sr) k u g v (W12_encZ _) (W13_enc _) (W13_enc _)
  unfold cmpC
  lnorm
  exact h1.trans h2

theorem stepAA (Pd Pr Sr : List Nat) (k g : Nat) :
    LL.Reach (cmpC Pd Pr Sr k 0 0 g) (cmpB (Pd ++ [k]) Pr Sr g) := by
  have h1 := markA Pd Pr (1 :: (List.replicate g 1 ++ (encZ Pd ++ (List.replicate k 2 ++
    ([3] ++ 1 :: enc Sr))))) k (by wt)
  have h2 := cmpAA (encZ Pd) (enc Pr) (enc Sr) k g (W12_encZ _) (W13_enc _) (W13_enc _)
  unfold cmpC cmpB
  lnorm
  exact h1.trans h2

/-- The marks undone after a mismatch: the first digit round begins. -/
theorem undo (Pd Pr R : List Nat) (k a g : Nat) (hR : W123 R) :
    LL.Reach (hd QLychrel.«RS» ([2, 1] ++ encZ Pd ++ List.replicate (k + 1) 2 ++ List.replicate a 3 ++ [1] ++
        enc Pr ++ 1 :: List.replicate g 1 ++ encZ Pd) R)
      (hdR QLychrel.«AU» [2, 1] (enc Pd ++ List.replicate (k + 1) 3 ++ List.replicate a 3 ++ [1] ++ enc Pr ++
        1 :: List.replicate g 1 ++ enc Pd ++ R)) := by
  have h1 := rsWalk Pd ([2, 1] ++ encZ Pd ++ List.replicate (k + 1) 2 ++ List.replicate a 3 ++ [1] ++
    enc Pr ++ 1 :: List.replicate g 1) R (by wt) hR
  have h2 := rsC (encZ Pd) (enc Pr) (enc Pd ++ R) k a g (W12_encZ _) (W13_enc _) (by wt)
  have h3 := rsWalk Pd [2, 1] (List.replicate (k + 1) 3 ++ List.replicate a 3 ++ [1] ++ enc Pr ++
    1 :: List.replicate g 1 ++ enc Pd ++ R) (by wt) (by wt)
  have h4 := rsD (enc Pd ++ List.replicate (k + 1) 3 ++ List.replicate a 3 ++ [1] ++ enc Pr ++
    1 :: List.replicate g 1 ++ enc Pd ++ R) (by wt)
  lnorm
  exact ((h1.trans h2).trans h3).trans h4

theorem rep_split {α : Type} (x : α) {a b n : Nat} (h : n = a + b) :
    List.replicate n x = List.replicate a x ++ List.replicate b x := by
  rw [h, List.replicate_append_replicate]

theorem stepNA (Pd Pr Sr : List Nat) (k u g : Nat) :
    LL.Reach (cmpC Pd Pr Sr k (u + 1) 0 g) (afS [] [] (Pd ++ (k + (u + 1)) :: Pr) (Pd ++ (k + 0) :: Sr) 0 g) := by
  have h1 := markN Pd Pr (1 :: (List.replicate g 1 ++ (encZ Pd ++ (List.replicate k 2 ++
    ([3] ++ 1 :: enc Sr))))) k u (by wt)
  have h2 := cmpNA (encZ Pd) (enc Pr) (enc Sr) k u g (W12_encZ _) (W13_enc _) (W13_enc _)
  have h3 := undo Pd Pr (3 :: (List.replicate k 3 ++ 1 :: enc Sr)) k (u + 1) g (by wt)
  unfold cmpC afS
  simp only [enc_append, enc_cons, blkU, Nat.add_zero]
  rw [rep_split 3 (n := k + (u + 1) + 1) (a := k + 1) (b := u + 1) (by omega)]
  lnorm
  exact (h1.trans h2).trans h3

theorem stepAN (Pd Pr Sr : List Nat) (k v g : Nat) :
    LL.Reach (cmpC Pd Pr Sr k 0 (v + 1) g) (afS [] [] (Pd ++ (k + 0) :: Pr) (Pd ++ (k + (v + 1)) :: Sr) 0 g) := by
  have h1 := markA Pd Pr (1 :: (List.replicate g 1 ++ (encZ Pd ++ (List.replicate k 2 ++
    (List.replicate (v + 2) 3 ++ 1 :: enc Sr))))) k (by wt)
  have h2 := cmpAN (encZ Pd) (enc Pr) (enc Sr) k g v (W12_encZ _) (W13_enc _) (W13_enc _)
  have h3 := undo Pd Pr (3 :: (List.replicate k 3 ++ 3 :: (List.replicate v 3 ++ 1 :: enc Sr))) k 0 g
    (by wt)
  unfold cmpC afS
  simp only [enc_append, enc_cons, blkU, Nat.add_zero]
  rw [rep_split 3 (n := k + (v + 1) + 1) (a := k + 1) (b := v + 1) (by omega)]
  lnorm
  exact (h1.trans h2).trans h3

theorem cmpInner (Pd Pr Sr : List Nat) (g : Nat) : ∀ a b k,
    LL.Reach (cmpC Pd Pr Sr k a b g) (if a = b then cmpB (Pd ++ [k + a]) Pr Sr g
      else afS [] [] (Pd ++ (k + a) :: Pr) (Pd ++ (k + b) :: Sr) 0 g) := by
  intro a
  induction a with
  | zero =>
    intro b k
    cases b with
    | zero => simpa using stepAA Pd Pr Sr k g
    | succ v => simpa using stepAN Pd Pr Sr k v g
  | succ u ih =>
    intro b k
    cases b with
    | zero => simpa using stepNA Pd Pr Sr k u g
    | succ v =>
      have h := (stepNN Pd Pr Sr k u v g).trans (ih v (k + 1))
      rw [show k + 1 + u = k + (u + 1) by omega, show k + 1 + v = k + (v + 1) by omega] at h
      by_cases e : u = v
      · simpa [e] using h
      · simpa [e] using h

theorem hdR_R0 (q : Nat) (A X : List Nat) : (hdR q A (1 :: X)).R 0 = 1 := rfl

theorem cmpGo : ∀ (P S Pd : List Nat) (g : Nat), P.length = S.length →
    (P = S → ∃ z, LL.Reach (cmpB Pd P S g) z ∧ z.q = QLychrel.«CQm» ∧ z.R 0 = 1) ∧
    (P ≠ S → LL.Reach (cmpB Pd P S g) (afS [] [] (Pd ++ P) (Pd ++ S) 0 g)) := by
  intro P
  induction P with
  | nil =>
    intro S Pd g hl
    cases S with
    | cons => simp at hl
    | nil =>
      refine ⟨fun _ => ⟨_, cqmWalk Pd [2, 1] _ (by wt) (by wt), rfl, hdR_R0 _ _ _⟩, fun h => absurd rfl h⟩
  | cons p P ih =>
    intro S Pd g hl
    cases S with
    | nil => simp at hl
    | cons s S =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have e : cmpB Pd (p :: P) (s :: S) g = cmpC Pd P S 0 p s g := by
        unfold cmpB cmpC
        lnorm
      have h := cmpInner Pd P S g p s 0
      rw [← e] at h
      by_cases hps : p = s
      · subst hps
        simp only [↓reduceIte, Nat.zero_add] at h
        obtain ⟨ih1, ih2⟩ := ih S (Pd ++ [p]) g hl
        refine ⟨fun hPS => ?_, fun hPS => ?_⟩
        · obtain ⟨z, hz, hq, hr⟩ := ih1 (List.cons.inj hPS).2
          exact ⟨z, h.trans hz, hq, hr⟩
        · have := ih2 (fun e => hPS (by rw [e]))
          simp only [List.append_assoc, List.singleton_append] at this
          exact h.trans this
      · simp only [hps, ↓reduceIte, Nat.zero_add] at h
        exact ⟨fun hPS => absurd (List.cons.inj hPS).1 hps, fun _ => h⟩

/-! ## One digit -/

theorem ploop (Mid : List Nat) (hMid : W13 Mid) : ∀ r A n, W123 A →
    LL.Reach (hdR QLychrel.«AU» A (List.replicate (r + 1) 3 ++ 1 :: (Mid ++ List.replicate n 3)))
      (hdR QLychrel.«AU» (A ++ List.replicate r 2) (3 :: 1 :: (Mid ++ List.replicate (n + r) 3))) := by
  intro r
  induction r with
  | zero => intro A n _; simpa using LTM.Reach.refl LL _
  | succ r ih =>
    intro A n hA
    have h1 := pbody A Mid r n hA hMid
    have h2 := ih (A ++ [2]) (n + 1) (by wt)
    rw [show n + 1 + r = n + (r + 1) by omega] at h2
    lnorm
    exact h1.trans h2

theorem sloop (Y W : List Nat) (hY : W123 Y) : ∀ r g n,
    LL.Reach (hdR QLychrel.«SU» (Y ++ 1 :: 1 :: List.replicate g 1)
        (3 :: (List.replicate r 3 ++ 1 :: (enc W ++ List.replicate n 3))))
      (hdR QLychrel.«SU» (Y ++ 1 :: 1 :: List.replicate (g + r) 1)
        (3 :: 1 :: (enc W ++ List.replicate (n + r) 3))) := by
  intro r
  induction r with
  | zero => intro g n; simpa using LTM.Reach.refl LL _
  | succ r ih =>
    intro g n
    have h1 := sbody Y (enc W) g r n hY (W13_enc _)
    have h2 := tslWalk W (Y ++ 1 :: 1 :: 1 :: (List.replicate g 1 ++ 3 :: (List.replicate r 3 ++ [1])))
      (3 :: List.replicate n 3) (by wt) (by wt)
    have h3 := sret Y (enc W ++ 3 :: List.replicate n 3) (g + 1) r hY (by wt)
    have h4 := ih (g + 1) (n + 1)
    rw [show g + 1 + r = g + (r + 1) by omega, show n + 1 + r = n + (r + 1) by omega] at h4
    lnorm
    exact ((h1.trans h2).trans h3).trans h4

/-- The new block of `n` units: digit `(n - 1) % 10`, carry `(n - 1) / 10`. -/
theorem countN (X : List Nat) (hX : W123 X) (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 20) :
    LL.Reach (hd QLychrel.«K1» (X ++ 1 :: List.replicate n 3) [3])
      (hd QLychrel.«CL0» [] (X ++ 1 :: (List.replicate ((n - 1) % 10 + 1) 3 ++
        1 :: List.replicate ((n - 1) / 10) 3))) := by
  by_cases h : n ≤ 10
  · have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using cnt1 X hX
    · simpa using cnt2 X hX
    · simpa using cnt3 X hX
    · simpa using cnt4 X hX
    · simpa using cnt5 X hX
    · simpa using cnt6 X hX
    · simpa using cnt7 X hX
    · simpa using cnt8 X hX
    · simpa using cnt9 X hX
    · simpa using cnt10 X hX
  · obtain ⟨z, rfl⟩ : ∃ z, n = z + 11 := ⟨n - 11, by omega⟩
    rw [show (z + 11 - 1) % 10 + 1 = z + 1 by omega, show (z + 11 - 1) / 10 = 1 by omega,
      rep_split 3 (n := z + 11) (a := z) (b := 11) rfl]
    have := cntC X z hX
    lnorm
    simpa using this

theorem cloop (T : List Nat) (c : Nat) (hT : W123 T) : ∀ b a,
    LL.Reach (hdR QLychrel.«CR» [3] (List.replicate a 3 ++ 1 :: (T ++ 1 :: (List.replicate b 3 ++
        2 :: (List.replicate a 2 ++ 1 :: List.replicate c 3)))))
      (hdR QLychrel.«CR» [3] (List.replicate (a + b) 3 ++ 1 :: (T ++ 1 :: (2 :: (List.replicate (a + b) 2 ++
        1 :: List.replicate c 3))))) := by
  intro b
  induction b with
  | zero => intro a; simpa using LTM.Reach.refl LL _
  | succ b ih =>
    intro a
    have h1 := cpb T a b c hT
    have h2 := ih (a + 1)
    rw [show a + 1 + b = a + (b + 1) by omega] at h2
    lnorm
    exact h1.trans h2

/-- The finished block is copied to the left end; back to `AU` at the next digit of `P`. -/
theorem copyGo (Lc Pz Mid : List Nat) (q z c : Nat) (hLc : W13 Lc) (hPz : W12 Pz) (hMid : W13 Mid) :
    LL.Reach (hd QLychrel.«CL0» [] (Lc ++ 2 :: 1 :: (Pz ++ 2 :: (List.replicate q 2 ++ 1 :: (Mid ++
        1 :: (List.replicate (z + 1) 3 ++ 1 :: List.replicate c 3))))))
      (hdR QLychrel.«AU» (List.replicate (z + 1) 3 ++ 1 :: (Lc ++ 2 :: 1 :: (Pz ++ 2 :: (List.replicate q 2 ++ [1]))))
        (Mid ++ 1 :: (List.replicate (z + 1) 3 ++ 1 :: List.replicate c 3))) := by
  have hT : W123 (Lc ++ 2 :: 1 :: (Pz ++ 2 :: (List.replicate q 2 ++ 1 :: Mid))) := by wt
  have h1 := cp0 _ z c hT
  have h2 := cloop _ c hT z 0
  have h3 := cpe Lc Pz Mid z q c hLc hPz hMid
  rw [Nat.zero_add] at h2
  lnorm
  exact (h1.trans h2).trans h3

/-- One digit: `P_j + S_j + c` becomes digit `j` of the sum (at both ends) and the carry. -/
theorem digitStep (zs Pd Pr Sr : List Nat) (p s c g : Nat) (hp : p < 10) (hs : s < 10) (hc : c ≤ 1) :
    LL.Reach (afS zs Pd (p :: Pr) (s :: Sr) c g)
      (afS (zs ++ [(p + s + c) % 10]) (Pd ++ [p]) Pr Sr ((p + s + c) / 10) (g + s + 2)) := by
  obtain ⟨V, hV, eV⟩ := shiftM Pr
  obtain ⟨V', hV', eV'⟩ := shiftM (Sr ++ zs)
  have eP : ∀ X, 1 :: (enc Pr ++ X) = V ++ 1 :: X := fun X => by
    rw [← List.cons_append, eV, List.append_assoc]; rfl
  have eS : ∀ X, 1 :: (enc Sr ++ (enc zs ++ X)) = V' ++ 1 :: X := fun X => by
    rw [← List.append_assoc, ← List.cons_append, ← enc_append, eV', List.append_assoc]; rfl
  have hA0 : W123 (enc zs.reverse ++ 2 :: 1 :: encZ Pd) := by wt
  have h1 := ploop (enc Pr ++ 1 :: (List.replicate g 1 ++ (blkU s ++ enc (Sr ++ zs)))) (by
    refine W13.app (W13_enc _) (W13.cons (by simp) (W13.app (W13.rep (by simp)) ?_))
    exact W13.app (W13.app (W13.rep (by simp)) (W13.cons (by simp) W13.nil)) (W13_enc _)) p _ c hA0
  have h2 := plast (enc zs.reverse ++ 2 :: 1 :: encZ Pd ++ List.replicate p 2) (enc Pr) (enc (Sr ++ zs)) g s
    (c + p) (by wt) (W13_enc _) (W13_enc _)
  have h3 := tslWalk (Sr ++ zs) (enc zs.reverse ++ 2 :: 1 :: encZ Pd ++ List.replicate p 2 ++ 2 :: 1 ::
    (enc Pr ++ 1 :: (List.replicate g 1 ++ 3 :: (List.replicate s 3 ++ [1])))) (3 :: List.replicate (c + p) 3)
    (by wt) (by wt)
  have hY : W123 (enc zs.reverse ++ 2 :: 1 :: encZ Pd ++ List.replicate p 2 ++ 2 :: V) := by wt
  have h4 := sret _ (enc (Sr ++ zs) ++ 3 :: List.replicate (c + p) 3) g s hY (by wt)
  have h5 := sloop _ (Sr ++ zs) hY s g (c + p + 1)
  have h6 := slast _ (enc (Sr ++ zs)) (g + s) (c + p + 1 + s) hY (W13_enc _)
  have h7 := countN (enc zs.reverse ++ 2 :: 1 :: encZ Pd ++ List.replicate p 2 ++ 2 :: V ++
    1 :: 1 :: 1 :: (List.replicate (g + s) 1 ++ V')) (by wt) (c + p + 1 + s) (by omega) (by omega)
  rw [show c + p + 1 + s - 1 = p + s + c by omega] at h7
  have h8 := copyGo (enc zs.reverse) (encZ Pd) (enc Pr ++ 1 :: 1 :: (List.replicate (g + s) 1 ++ V')) p
    ((p + s + c) % 10) ((p + s + c) / 10) (W13_enc _) (W12_encZ _) (by
      refine W13.app (W13_enc _) (W13.cons (by simp) (W13.cons (by simp) (W13.app (W13.rep (by simp)) hV'))))
  unfold afS
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]
  lnorm
  simp only [← eP, ← eS] at h4 h5 h6 h7 h8
  lnorm
  exact ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8

/-! ## Round end -/

theorem endNoCarry (zs P : List Nat) (g : Nat) (hzs : zs ≠ []) :
    LL.Reach (afS zs P [] [] 0 g) (cqS zs.reverse zs ((encZ P).length + g + 2)) := by
  obtain ⟨V, hV, eV⟩ := encSnoc hzs
  have h := er0 (enc zs.reverse) (encZ P) V g (W13_enc _) (W12_encZ _) hV
  unfold afS cqS
  rw [eV, rep_split 1 (n := (encZ P).length + g + 2) (a := (encZ P).length + 2) (b := g) (by omega)]
  lnorm
  exact h

theorem endCarry (zs P : List Nat) (g : Nat) (hzs : zs ≠ []) (hP : P ≠ []) :
    LL.Reach (afS zs P [] [] 1 g) (afS (zs ++ [1]) P [] [] 0 g) := by
  obtain ⟨V, hV, eV⟩ := encSnoc hzs
  obtain ⟨P', q, rfl⟩ : ∃ P' q, P = P' ++ [q] :=
    ⟨P.dropLast, P.getLast hP, (List.dropLast_concat_getLast hP).symm⟩
  have h1 := er1 (enc zs.reverse) (encZ (P' ++ [q])) (enc zs) g (W13_enc _) (W12_encZ _) (W13_enc _)
  have h2 := copyGo (enc zs.reverse) (encZ P') (1 :: (List.replicate g 1 ++ V)) q 1 0 (W13_enc _) (W12_encZ _)
    (W13.cons (by simp) (W13.app (W13.rep (by simp)) hV))
  unfold afS
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]
  rw [enc_append, eV] at *
  lnorm
  exact h1.trans h2

/-! ## Addition -/

/-- Digit-wise addition with carry, least significant digit first. -/
def addD : Nat → List Nat → List Nat → List Nat
  | c, p :: P, s :: S => (p + s + c) % 10 :: addD ((p + s + c) / 10) P S
  | c, _, _ => if c = 0 then [] else [c]

theorem addD_nil (c : Nat) : addD c [] [] = if c = 0 then [] else [c] := by
  simp [addD]

theorem addD_cons (c p s : Nat) (P S : List Nat) :
    addD c (p :: P) (s :: S) = (p + s + c) % 10 :: addD ((p + s + c) / 10) P S := by
  simp [addD]

theorem addGo : ∀ (P S zs Pd : List Nat) (c g : Nat), P.length = S.length → zs.length = Pd.length →
    Pd ++ P ≠ [] → (∀ d ∈ P, d < 10) → (∀ d ∈ S, d < 10) → c ≤ 1 →
    ∃ g', LL.Reach (afS zs Pd P S c g) (cqS (zs ++ addD c P S).reverse (zs ++ addD c P S) g') := by
  intro P
  induction P with
  | nil =>
    intro S zs Pd c g hl hz hne _ _ hc
    cases S with
    | cons => simp at hl
    | nil =>
      have hPd : Pd ≠ [] := by simpa using hne
      have hzs : zs ≠ [] := fun h => hPd (List.eq_nil_of_length_eq_zero (by rw [← hz, h]; rfl))
      rw [addD_nil]
      by_cases h0 : c = 0
      · subst h0
        simp only [↓reduceIte, List.append_nil]
        exact ⟨_, endNoCarry zs Pd g hzs⟩
      · have h1 : c = 1 := by omega
        subst h1
        simp only [Nat.one_ne_zero, ↓reduceIte]
        exact ⟨_, (endCarry zs Pd g hzs hPd).trans
          (endNoCarry (zs ++ [1]) Pd g (by simp))⟩
  | cons p P ih =>
    intro S zs Pd c g hl hz _ hP hS hc
    cases S with
    | nil => simp at hl
    | cons s S =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hp : p < 10 := hP p (by simp)
      have hs : s < 10 := hS s (by simp)
      obtain ⟨g', h⟩ := ih S (zs ++ [(p + s + c) % 10]) (Pd ++ [p]) ((p + s + c) / 10) (g + s + 2) hl
        (by simp [hz]) (by simp) (fun d hd => hP d (by simp [hd])) (fun d hd => hS d (by simp [hd]))
        (by omega)
      refine ⟨g', (digitStep zs Pd P S p s c g hp hs hc).trans ?_⟩
      rw [addD_cons]
      simpa using h

/-! ## Decimal arithmetic -/

/-- A decimal digit list, least significant first, with no leading zero. -/
def Canon : List Nat → Prop
  | [] => True
  | d :: L => d < 10 ∧ (L = [] → d ≠ 0) ∧ Canon L

theorem canon_lt : ∀ L, Canon L → ∀ d ∈ L, d < 10
  | [], _, _, h => nomatch h
  | e :: L, h, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h.1
    · exact canon_lt L h.2.2 d hd

theorem ofDigits_pos : ∀ L, Canon L → L ≠ [] → 0 < ZC.ofDigits L
  | [], _, h => absurd rfl h
  | d :: L, h, _ => by
    show 0 < d + 10 * ZC.ofDigits L
    by_cases hL : L = []
    · have := h.2.1 hL; omega
    · have := ofDigits_pos L h.2.2 hL; omega

theorem digitsF_ofDigits : ∀ L, Canon L → ∀ f, ZC.ofDigits L ≤ f → ZC.digitsF f (ZC.ofDigits L) = L
  | [], _, f, _ => by cases f <;> rfl
  | d :: L, h, f, hf => by
    have hpos := ofDigits_pos (d :: L) h (by simp)
    have hx : ZC.ofDigits (d :: L) = d + 10 * ZC.ofDigits L := rfl
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hd := h.1
    rw [hx] at hf hpos ⊢
    show (if d + 10 * ZC.ofDigits L = 0 then [] else
      (d + 10 * ZC.ofDigits L) % 10 :: ZC.digitsF f ((d + 10 * ZC.ofDigits L) / 10)) = d :: L
    rw [ite_eq_right (by omega), show (d + 10 * ZC.ofDigits L) % 10 = d by omega,
      show (d + 10 * ZC.ofDigits L) / 10 = ZC.ofDigits L by omega,
      digitsF_ofDigits L h.2.2 f (by omega)]

theorem digits_ofDigits (L : List Nat) (h : Canon L) : ZC.digits (ZC.ofDigits L) = L :=
  digitsF_ofDigits L h _ (Nat.le_refl _)

theorem ofDigits_digitsF : ∀ f x, x ≤ f → ZC.ofDigits (ZC.digitsF f x) = x
  | 0, x, h => by have : x = 0 := by omega
                  subst this; rfl
  | f + 1, x, h => by
    show ZC.ofDigits (if x = 0 then [] else x % 10 :: ZC.digitsF f (x / 10)) = x
    by_cases hx : x = 0
    · subst hx; rfl
    · rw [ite_eq_right hx]
      show x % 10 + 10 * ZC.ofDigits (ZC.digitsF f (x / 10)) = x
      rw [ofDigits_digitsF f (x / 10) (by omega)]
      omega

theorem canon_digitsF : ∀ f x, x ≤ f → Canon (ZC.digitsF f x)
  | 0, _, _ => trivial
  | f + 1, x, h => by
    show Canon (if x = 0 then [] else x % 10 :: ZC.digitsF f (x / 10))
    by_cases hx : x = 0
    · rw [ite_eq_left hx]; trivial
    · rw [ite_eq_right hx]
      refine ⟨by omega, fun he => ?_, canon_digitsF f (x / 10) (by omega)⟩
      have := ofDigits_digitsF f (x / 10) (by omega)
      rw [he] at this
      change 0 = x / 10 at this
      omega

theorem canon_digits (x : Nat) : Canon (ZC.digits x) := canon_digitsF x x (Nat.le_refl _)

theorem ofDigits_digits (x : Nat) : ZC.ofDigits (ZC.digits x) = x := ofDigits_digitsF x x (Nat.le_refl _)

theorem digits_ne_nil {x : Nat} (hx : 0 < x) : ZC.digits x ≠ [] := by
  intro h
  have := ofDigits_digits x
  rw [h] at this
  change 0 = x at this
  omega

theorem addD_val : ∀ (P S : List Nat) (c : Nat), P.length = S.length →
    ZC.ofDigits (addD c P S) = ZC.ofDigits P + ZC.ofDigits S + c
  | [], [], c, _ => by
    rw [addD_nil]
    by_cases h : c = 0
    · subst h; rfl
    · rw [ite_eq_right h]; show c + 10 * 0 = 0 + 0 + c; omega
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | p :: P, s :: S, c, h => by
    rw [addD_cons]
    show (p + s + c) % 10 + 10 * ZC.ofDigits (addD ((p + s + c) / 10) P S) =
      p + 10 * ZC.ofDigits P + (s + 10 * ZC.ofDigits S) + c
    rw [addD_val P S _ (by simpa using h)]
    omega

theorem addD_canon : ∀ (P S : List Nat) (c : Nat), P.length = S.length → (∀ d ∈ P, d < 10) → Canon S →
    S ≠ [] → c ≤ 1 → Canon (addD c P S)
  | [], [], _, _, _, _, h, _ => absurd rfl h
  | [], _ :: _, _, h, _, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _, _ => by simp at h
  | p :: P, s :: S, c, hl, hP, hS, _, hc => by
    rw [addD_cons]
    have hp : p < 10 := hP p (by simp)
    have hs : s < 10 := hS.1
    by_cases hS0 : S = []
    · subst hS0
      obtain rfl : P = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      have hs0 : s ≠ 0 := hS.2.1 rfl
      rw [addD_nil]
      by_cases h0 : (p + s + c) / 10 = 0
      · rw [ite_eq_left h0]
        exact ⟨by omega, fun _ => by omega, trivial⟩
      · rw [ite_eq_right h0]
        exact ⟨by omega, fun h => by simp at h, by omega, fun _ => h0, trivial⟩
    · have ih := addD_canon P S ((p + s + c) / 10) (by simpa using hl) (fun d hd => hP d (by simp [hd]))
        hS.2.2 hS0 (by omega)
      refine ⟨by omega, fun he => ?_, ih⟩
      obtain ⟨s', S', rfl⟩ : ∃ s' S', S = s' :: S' := by
        cases S with
        | nil => exact absurd rfl hS0
        | cons s' S' => exact ⟨s', S', rfl⟩
      cases P with
      | nil => simp at hl
      | cons p' P => rw [addD_cons] at he; nomatch he

/-- `digits (x + rev x)` is the digit-wise sum of `rev x`'s and `x`'s digits. -/
theorem addD_revAdd {x : Nat} (hx : 0 < x) :
    addD 0 (ZC.digits x).reverse (ZC.digits x) = ZC.digits (ZC.revAdd x) := by
  have hc := addD_canon (ZC.digits x).reverse (ZC.digits x) 0 (by simp)
    (fun d hd => canon_lt _ (canon_digits x) d (List.mem_reverse.1 hd)) (canon_digits x) (digits_ne_nil hx)
    (by omega)
  rw [← digits_ofDigits _ hc, addD_val _ _ _ (by simp), ofDigits_digits]
  unfold ZC.revAdd
  congr 1
  omega

theorem revAddIter_succ : ∀ n x, ZC.revAddIter (n + 1) x = ZC.revAdd (ZC.revAddIter n x)
  | 0, _ => rfl
  | n + 1, x => revAddIter_succ n (ZC.revAdd x)

theorem revAddIter_pos : ∀ n, 0 < ZC.revAddIter n 196
  | 0 => by decide
  | n + 1 => by
    rw [revAddIter_succ]
    have := revAddIter_pos n
    unfold ZC.revAdd
    omega

/-! ## Rounds -/

theorem reach_pos {c c' : ZC} (h : LL.Reach c c') (hq : c.q ≠ c'.q) : ∃ n, 0 < n ∧ LL.zrun n c = some c' := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_, hn⟩
  cases n with
  | zero => cases hn; exact absurd rfl hq
  | succ n => omega

/-- One round from `x`: halt if `x` is a palindrome, else the round for `x + rev x`. -/
theorem round (x g : Nat) (hx : 0 < x) :
    (ZC.digits x = (ZC.digits x).reverse →
      ∃ z, LL.Reach (cqS (ZC.digits x).reverse (ZC.digits x) g) z ∧ z.q = QLychrel.«CQm» ∧ z.R 0 = 1) ∧
    (ZC.digits x ≠ (ZC.digits x).reverse → ∃ g' n, 0 < n ∧
      LL.zrun n (cqS (ZC.digits x).reverse (ZC.digits x) g) =
        some (cqS (ZC.digits (ZC.revAdd x)).reverse (ZC.digits (ZC.revAdd x)) g')) := by
  have h0 : LL.Reach (cqS (ZC.digits x).reverse (ZC.digits x) g) (cmpB [] (ZC.digits x).reverse (ZC.digits x) g) := by
    have := cqStart (enc (ZC.digits x).reverse ++ 1 :: (List.replicate g 1 ++ enc (ZC.digits x))) (by wt)
    unfold cqS cmpB
    lnorm
    exact this
  obtain ⟨hc1, hc2⟩ := cmpGo (ZC.digits x).reverse (ZC.digits x) [] g (by simp)
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨z, hz, hq, hr⟩ := hc1 hp.symm
    exact ⟨z, h0.trans hz, hq, hr⟩
  · have h1 := h0.trans (hc2 (Ne.symm hp))
    obtain ⟨n1, hn1, e1⟩ := reach_pos h1 (by show QLychrel.«CQ» ≠ QLychrel.«AU»; decide)
    simp only [List.nil_append] at e1
    have hd := canon_digits x
    obtain ⟨g', n2, e2⟩ := addGo (ZC.digits x).reverse (ZC.digits x) [] [] 0 g (by simp) rfl
      (by simpa using digits_ne_nil hx) (fun d hd' => canon_lt _ hd d (List.mem_reverse.1 hd'))
      (canon_lt _ hd) (by omega)
    rw [List.nil_append, addD_revAdd hx] at e2
    exact ⟨g', n1 + n2, by omega, by rw [LTM.zrun_add, e1]; exact e2⟩

theorem zconf_pre' (k : Nat) : ∀ m y, LL.zconf (k + m) = some y → ∃ y', LL.zconf k = some y' := by
  intro m
  induction m with
  | zero => intro y h; exact ⟨y, h⟩
  | succ m ih =>
    intro y h
    have h' : (LL.zconf (k + m)).bind LL.zstep = some y := h
    cases e : LL.zconf (k + m) with
    | none => rw [e] at h'; cases h'
    | some z => exact ih z e

/-- The blank tape reaches the first round, for `196`. -/
theorem start : ∃ k g, LL.zconf k = some (cqS (ZC.digits 196).reverse (ZC.digits 196) g) := by
  have h1 : LL.Reach ⟨0, blank, blank⟩ (afS [] [] [0, 0, 0] [6, 9, 1] 0 0) := init
  obtain ⟨g', n, e⟩ := addGo [0, 0, 0] [6, 9, 1] [] [] 0 0 rfl rfl (by simp) (by decide) (by decide) (by omega)
  obtain ⟨m, hm⟩ := h1.trans ⟨n, e⟩
  have hd : ZC.digits 196 = [] ++ addD 0 [0, 0, 0] [6, 9, 1] := by decide
  rw [hd]
  exact ⟨0 + m, g', (zconf_add LL 0 m rfl hm).1⟩

/-- `ZC.revAddIter r 196` is a palindrome. -/
def Pal (r : Nat) : Prop :=
  ZC.digits (ZC.revAddIter r 196) = (ZC.digits (ZC.revAddIter r 196)).reverse

/-- Without a palindrome before round `r`, the machine reaches round `r`, after at least `r` steps. -/
theorem reachRound : ∀ r, (∀ r' < r, ¬ Pal r') → ∃ k g, r ≤ k ∧
    LL.zconf k = some (cqS (ZC.digits (ZC.revAddIter r 196)).reverse (ZC.digits (ZC.revAddIter r 196)) g) := by
  intro r
  induction r with
  | zero =>
    intro _
    obtain ⟨k, g, h⟩ := start
    exact ⟨k, g, Nat.zero_le _, h⟩
  | succ r ih =>
    intro hnp
    obtain ⟨k, g, hk, h⟩ := ih fun r' hr' => hnp r' (by omega)
    obtain ⟨g', n, hn, e⟩ := (round _ g (revAddIter_pos r)).2 (hnp r (by omega))
    rw [← revAddIter_succ] at e
    exact ⟨k + n, g', by omega, (zconf_add LL k n h e).1⟩

theorem haltAt (r : Nat) (hp : Pal r) (hnp : ∀ r' < r, ¬ Pal r') :
    ∃ k c, lychrelLogic.conf k = some c ∧ (c.q, c.tape c.head) ∈ lychrelHalt := by
  obtain ⟨k, g, -, h⟩ := reachRound r hnp
  obtain ⟨z, ⟨n, hn⟩, hq, hr⟩ := (round _ g (revAddIter_pos r)).1 hp
  obtain ⟨c, hc, hrel⟩ := zconf_rel LL (k + n) z (zconf_add LL k n h hn).1
  refine ⟨k + n, c, hc, ?_⟩
  have h1 : c.q = 11 := by rw [hrel.q, hq]; rfl
  have h2 : c.tape c.head = 1 := by
    have := hrel.R 0
    simp at this
    rw [this, hr]
  rw [h1, h2]
  simp [lychrelHalt]

theorem haltOf : ∀ n, (∃ r ≤ n, Pal r) → ∃ k c, lychrelLogic.conf k = some c ∧ (c.q, c.tape c.head) ∈ lychrelHalt := by
  intro n
  induction n with
  | zero =>
    rintro ⟨r, hr, hp⟩
    obtain rfl : r = 0 := by omega
    exact haltAt 0 hp fun r' h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rintro ⟨r, hr, hp⟩
    by_cases h : ∃ r' ≤ n, Pal r'
    · exact ih h
    · have hr' : r = n + 1 := by
        refine Nat.le_antisymm hr (Nat.not_lt.1 fun hlt => h ⟨r, by omega, hp⟩)
      subst hr'
      exact haltAt (n + 1) hp fun r' hr' hp' => h ⟨r', by omega, hp'⟩

end ZP.Lyc

/-- The 196 machine halts iff 196 is not a Lychrel number: some number on its reverse-and-add
trajectory is a palindrome. -/
theorem ZC.lychrelHalts_iff : ZC.Halts ZC.lychrelMachine ↔ ¬ ZC.Lychrel196 := by
  refine ZP.lychrel_halts_iff ZC.Lychrel196 (fun hL k => ?_) (fun hL => ?_)
  · obtain ⟨k', g, hk, h⟩ := ZP.Lyc.reachRound k fun r _ => hL r
    obtain ⟨y, hy⟩ := ZP.Lyc.zconf_pre' k (k' - k) _ (by rw [Nat.add_sub_cancel' hk]; exact h)
    obtain ⟨c, hc, -⟩ := ZP.zconf_rel _ k y hy
    exact ⟨c, hc⟩
  · have : ∃ n, ZP.Lyc.Pal n := Classical.byContradiction fun h => hL fun n hn => h ⟨n, hn⟩
    obtain ⟨n, hn⟩ := this
    exact ZP.Lyc.haltOf n ⟨n, Nat.le_refl _, hn⟩
