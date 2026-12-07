module

public import ZP.Cryptid.SingmasterSeg
public import ZP.Cryptid.CertSingmaster
public import ZP.GenStep

@[expose] public section

/-!
# The Singmaster machine beeps infinitely often iff Singmaster's conjecture fails

`singmasterLogic` (`cryptids/singmaster.py`) keeps `1^R M  M  row_0 M  row_1 M  ..` on its tape: a
record `R`, then the rows of Pascal's triangle in unary, an entry `1^e M` each and every row closed
by an extra `M`. Reading a row end as an empty entry, the tape is `R` followed by the entries of a
token list. For `a = 1, 2, …` it builds row `a` from row `a - 1` (each old entry copied twice to the
end, so the new entries are the sums of neighbours), copies `a = C(a, a - 1)` past a blank, and
compares every token with that copy: a match uses up a unit of `R`, or, with none left, grows `R`
by one and beeps. So round `a` beeps iff `a` occurs more often in rows `0, …, a` than the record so
far, and the record ends at the largest such count. The segments are `ZP/Cryptid/SingmasterSeg.lean`
(`formal/scripts/gen_singmaster.py`).
-/

namespace ZP.SM

open ZP.Cry

/-- List normal form. -/
theorem rep_add {α : Type} (m k : Nat) (x : α) :
    List.replicate (m + k) x = List.replicate m x ++ List.replicate k x :=
  List.replicate_append_replicate.symm

/-- List normal form. -/
macro "cnorm" : tactic => `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append,
  List.append_nil, List.singleton_append, List.replicate_succ, List.replicate_zero, rep_cons_comm,
  rep_add, Nat.zero_add, Nat.add_zero] at *)

@[simp] theorem w0_nil : W0123 [] := W0123.nil
@[simp] theorem w0_app {u v : List Nat} : W0123 (u ++ v) ↔ W0123 u ∧ W0123 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
    fun h => W0123.app h.1 h.2⟩
@[simp] theorem w0_cons {a : Nat} {u : List Nat} : W0123 (a :: u) ↔ a < 4 ∧ W0123 u :=
  ⟨fun h => ⟨by have := h a (by simp); simp [S0123] at this; omega, fun b hb => h b (by simp [hb])⟩,
    fun h => W0123.cons h.1 h.2⟩
@[simp] theorem w0_rep {k a : Nat} (ha : a < 4) : W0123 (List.replicate k a) := W0123.rep ha
@[simp] theorem w1_nil : W123 [] := W123.nil
@[simp] theorem w1_app {u v : List Nat} : W123 (u ++ v) ↔ W123 u ∧ W123 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
    fun h => W123.app h.1 h.2⟩
@[simp] theorem w1_cons {a : Nat} {u : List Nat} : W123 (a :: u) ↔ (a = 1 ∨ a = 2 ∨ a = 3) ∧ W123 u :=
  ⟨fun h => ⟨by have := h a (by simp); simpa [S123] using this, fun b hb => h b (by simp [hb])⟩,
    fun h => W123.cons h.1 h.2⟩
@[simp] theorem w1_rep {k a : Nat} (ha : a = 1 ∨ a = 2 ∨ a = 3) : W123 (List.replicate k a) := W123.rep ha
@[simp] theorem w3_nil : W13 [] := W13.nil
@[simp] theorem w3_app {u v : List Nat} : W13 (u ++ v) ↔ W13 u ∧ W13 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
    fun h => W13.app h.1 h.2⟩
@[simp] theorem w3_cons {a : Nat} {u : List Nat} : W13 (a :: u) ↔ (a = 1 ∨ a = 3) ∧ W13 u :=
  ⟨fun h => ⟨by have := h a (by simp); simpa [S13] using this, fun b hb => h b (by simp [hb])⟩,
    fun h => W13.cons h.1 h.2⟩
@[simp] theorem w3_rep {k a : Nat} (ha : a = 1 ∨ a = 3) : W13 (List.replicate k a) := W13.rep ha
@[simp] theorem w2_nil : W23 [] := W23.nil
@[simp] theorem w2_rep {k a : Nat} (ha : a = 2 ∨ a = 3) : W23 (List.replicate k a) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  rcases ha with rfl | rfl <;> simp [S23]

/-! ## Encodings -/

/-- An entry `1^e M`; a row end is the empty entry. -/
def ent (e : Nat) : List Nat := List.replicate e 3 ++ [1]

def enc : List Nat → List Nat
  | [] => []
  | e :: es => ent e ++ enc es

/-- An old entry once copied: its units blank. -/
def encB : List Nat → List Nat
  | [] => []
  | e :: es => List.replicate e 0 ++ 1 :: encB es

@[simp] theorem enc_nil : enc [] = [] := rfl
@[simp] theorem enc_cons (e : Nat) (es : List Nat) : enc (e :: es) = List.replicate e 3 ++ 1 :: enc es := by
  simp [enc, ent]

theorem enc_append : ∀ l m : List Nat, enc (l ++ m) = enc l ++ enc m
  | [], _ => rfl
  | e :: l, m => by simp [enc_append l m]

@[simp] theorem w3_enc : ∀ l : List Nat, W13 (enc l)
  | [] => W13.nil
  | e :: l => by simp [w3_enc l]

@[simp] theorem w0_encB : ∀ l : List Nat, W0123 (encB l)
  | [] => W0123.nil
  | e :: l => by simp [encB, w0_encB l]

/-- The new row from the old, an open entry `o` carried: the closed entries ... -/
def cl : Nat → List Nat → List Nat
  | _, [] => []
  | o, e :: es => (o + e) :: cl e es

/-- ... and the entry left open. -/
def op : Nat → List Nat → Nat
  | o, [] => o
  | _, e :: es => op e es

/-- The next row of Pascal's triangle. -/
def nxt (es : List Nat) : List Nat := cl 0 es ++ [op 0 es]

/-! ## The next row -/

/-- Back over the entries of the last row. -/
theorem blScan : ∀ es : List Nat, ∀ X R : List Nat, W0123 X → W0123 R → (∀ e ∈ es, 1 ≤ e) →
    LL.Reach (hd QSingmaster.«BLs» (X ++ 1 :: enc es) R) (hd QSingmaster.«BLs» (X ++ [1]) (enc es ++ R))
  | [], X, R, _, _, _ => by simpa using LTM.Reach.refl LL _
  | e :: es, X, R, hX, hR, he => by
    obtain ⟨c, rfl⟩ : ∃ c, e = c + 1 := ⟨e - 1, by have := he e (by simp); omega⟩
    have h1 := blScan es (X ++ 1 :: List.replicate (c + 1) 3) R (by simp [hX]) hR fun x hx => he x (by simp [hx])
    have h2 := blsEnt X (enc es ++ R) c hX (by simp [hR, W13.w0])
    simp only [enc_cons]
    cnorm
    exact h1.trans h2

/-- Copy 1 of an entry. -/
theorem cpLoop (X Y : List Nat) (hX : W0123 X) (hY : W13 Y) : ∀ c j k : Nat,
    LL.Reach (hdR QSingmaster.«CX» (X ++ List.replicate j 2) (List.replicate c 3 ++ 1 :: (Y ++ List.replicate k 3)))
      (hdR QSingmaster.«CX» (X ++ List.replicate (j + c) 2) (1 :: (Y ++ List.replicate (k + c) 3))) := by
  intro c
  induction c with
  | zero => intro j k; simpa using LTM.Reach.refl LL _
  | succ c ih =>
    intro j k
    have h1 := cpUnit (X ++ List.replicate j 2) Y c k (by simp [hX]) hY
    have h2 := ih (j + 1) (k + 1)
    rw [show j + 1 + c = j + (c + 1) by omega, show k + 1 + c = k + (c + 1) by omega] at h2
    cnorm
    exact h1.trans h2

/-- Copy 2 of an entry. -/
theorem cyLoop (X Y : List Nat) (hX : W0123 X) (hY : W13 Y) : ∀ c j k : Nat,
    LL.Reach (hdR QSingmaster.«CY» (X ++ List.replicate j 0) (2 :: (List.replicate c 2 ++ 1 :: (Y ++ List.replicate k 3))))
      (hdR QSingmaster.«NX» (X ++ List.replicate (j + c + 1) 0 ++ [1]) (Y ++ List.replicate (k + c + 1) 3)) := by
  intro c
  induction c with
  | zero =>
    intro j k
    have h := cyLast (X ++ List.replicate j 0) Y k (by simp [hX]) hY
    cnorm
    exact h
  | succ c ih =>
    intro j k
    have h1 := cyUnit X Y j c k hX hY
    have h2 := ih (j + 1) (k + 1)
    rw [show j + 1 + c + 1 = j + (c + 1) + 1 by omega, show k + 1 + c + 1 = k + (c + 1) + 1 by omega] at h2
    cnorm
    exact h1.trans h2

/-- One old entry `e` copied twice: the new entry `o + e` closed, `e` left open. -/
theorem entStep (X Y : List Nat) (hX : W0123 X) (hY : W13 Y) (e o : Nat) (he : 1 ≤ e) :
    LL.Reach (hdR QSingmaster.«NX» (X ++ [1]) (List.replicate e 3 ++ 1 :: (Y ++ List.replicate o 3)))
      (hdR QSingmaster.«NX» (X ++ [1] ++ List.replicate e 0 ++ [1])
        (Y ++ List.replicate (o + e) 3 ++ 1 :: List.replicate e 3)) := by
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 1 := ⟨e - 1, by omega⟩
  have h1 := cpFirst (X ++ [1]) Y c o (by simp [hX]) hY
  have h2 := cpLoop (X ++ [1]) Y (by simp [hX]) hY c 1 (o + 1)
  have h3 := cpClose X Y c (o + 1 + c) hX hY
  have h4 := cyLoop (X ++ [1]) (Y ++ List.replicate (o + 1 + c) 3 ++ [1]) (by simp [hX]) (by simp [hY]) c 0 0
  cnorm
  exact h1.trans (h2.trans (h3.trans h4))

/-- Every old entry copied. -/
theorem rowLoop : ∀ es : List Nat, ∀ X N : List Nat, ∀ o : Nat, W0123 X → W13 N → (∀ e ∈ es, 1 ≤ e) →
    LL.Reach (hdR QSingmaster.«NX» (X ++ [1]) (enc es ++ 1 :: (N ++ List.replicate o 3)))
      (hdR QSingmaster.«NX» (X ++ 1 :: encB es) (1 :: (N ++ enc (cl o es) ++ List.replicate (op o es) 3)))
  | [], X, N, o, _, _, _ => by simpa [encB, cl, op] using LTM.Reach.refl LL _
  | e :: es, X, N, o, hX, hN, he => by
    have h1 := entStep X (enc es ++ 1 :: N) hX (by simp [hN]) e o (he e (by simp))
    have h2 := rowLoop es (X ++ 1 :: List.replicate e 0) (N ++ List.replicate (o + e) 3 ++ [1]) e
      (by simp [hX]) (by simp [hN]) fun x hx => he x (by simp [hx])
    simp only [encB, cl, op, enc_cons, List.append_assoc, List.cons_append, List.nil_append] at h1 h2 ⊢
    exact h1.trans h2

/-- Restore the old entries. -/
theorem rsLoop : ∀ es : List Nat, ∀ X R : List Nat, W0123 X → W0123 R → (∀ e ∈ es, 1 ≤ e) →
    LL.Reach (hd QSingmaster.«RS1» (X ++ 1 :: encB es) R) (hd QSingmaster.«RS1» (X ++ [1]) (enc es ++ R))
  | [], X, R, _, _, _ => by simpa [encB] using LTM.Reach.refl LL _
  | e :: es, X, R, hX, hR, he => by
    obtain ⟨c, rfl⟩ : ∃ c, e = c + 1 := ⟨e - 1, by have := he e (by simp); omega⟩
    have h1 := rsLoop es (X ++ 1 :: List.replicate (c + 1) 0) R (by simp [hX]) hR fun x hx => he x (by simp [hx])
    have h2 := rsEnt X (enc es ++ R) c hX (by simp [hR, W13.w0])
    simp only [encB, enc_cons]
    cnorm
    exact h1.trans h2

theorem encB_ends : ∀ l : List Nat, ∃ W, 1 :: encB l = W ++ [1]
  | [] => ⟨[], rfl⟩
  | e :: l => by
    obtain ⟨W, hW⟩ := encB_ends l
    exact ⟨1 :: List.replicate e 0 ++ W, by simp [encB, hW]⟩

theorem encB_append : ∀ l m : List Nat, encB (l ++ m) = encB l ++ encB m
  | [], _ => rfl
  | e :: l, m => by simp [encB, encB_append l m]

theorem enc_nxt (es : List Nat) : enc (nxt es) = enc (cl 0 es) ++ List.replicate (op 0 es) 3 ++ [1] := by
  simp [nxt, enc_append]

theorem dropLast_snoc (es : List Nat) (hne : es ≠ []) : es = es.dropLast ++ [es.getLast hne] :=
  (List.dropLast_concat_getLast hne).symm

/-- Row `a` built from row `a - 1`: back to its start, every entry copied twice, the old row
restored. -/
theorem rowPhase (Z : List Nat) (hZ : W0123 Z) (es : List Nat) (hes : ∀ e ∈ es, 1 ≤ e) (hne : es ≠ []) :
    LL.Reach (hd QSingmaster.«BL1» (Z ++ [3, 1, 1] ++ enc es ++ [1]) [])
      (hdR QSingmaster.«CC0» (Z ++ [3]) (1 :: 1 :: (enc es ++ 1 :: (enc (nxt es) ++ [1])))) := by
  have hsplit := dropLast_snoc es hne
  generalize es.dropLast = es0 at hsplit
  generalize es.getLast hne = el at hsplit
  subst hsplit
  obtain ⟨c, rfl⟩ : ∃ c, el = c + 1 := ⟨el - 1, by have := hes el (by simp); omega⟩
  have hes0 : ∀ e ∈ es0, 1 ≤ e := fun e he => hes e (by simp [he])
  have h1 := bl1 (Z ++ [3, 1, 1] ++ enc es0 ++ List.replicate (c + 1) 3) (by simp [hZ, W13.w0])
  have h2 := blScan (es0 ++ [c + 1]) (Z ++ [3, 1]) [1] (by simp [hZ]) (by simp) hes
  have h3 := blsEnd (Z ++ [3]) (enc (es0 ++ [c + 1]) ++ [1]) (by simp [hZ]) (by simp [W13.w0])
  have h4 := rowLoop (es0 ++ [c + 1]) (Z ++ [3, 1]) [] 0 (by simp [hZ]) (by simp) hes
  obtain ⟨W, hW⟩ := encB_ends es0
  have hW0 : W0123 W := by
    have : W0123 (1 :: encB es0) := by simp
    rw [hW] at this; simpa using this
  have h5 := rowEnd (Z ++ [3, 1] ++ W) (enc (cl 0 (es0 ++ [c + 1]))) c (op 0 (es0 ++ [c + 1]))
    (by simp [hZ, hW0]) (by simp)
  have h6 := rsLoop es0 (Z ++ [3, 1]) (3 :: (List.replicate c 3 ++ 1 :: 1 :: (enc (cl 0 (es0 ++ [c + 1])) ++
    (List.replicate (op 0 (es0 ++ [c + 1])) 3 ++ [1, 1])))) (by simp [hZ]) (by simp [W13.w0]) hes0
  have h7 := rsEnd Z (enc es0 ++ 3 :: (List.replicate c 3 ++ 1 :: 1 :: (enc (cl 0 (es0 ++ [c + 1])) ++
    (List.replicate (op 0 (es0 ++ [c + 1])) 3 ++ [1, 1])))) hZ (by simp [W13.w0])
  have e5 : Z ++ 3 :: 1 :: 1 :: encB (es0 ++ [c + 1]) = (Z ++ [3, 1] ++ W) ++ 1 :: 0 :: (List.replicate c 0 ++ [1]) := by
    have : encB (es0 ++ [c + 1]) = encB es0 ++ List.replicate (c + 1) 0 ++ [1] := by
      rw [encB_append]; simp [encB]
    rw [this]
    have hW' : 1 :: (encB es0 ++ List.replicate (c + 1) 0 ++ [1]) = W ++ 1 :: 0 :: (List.replicate c 0 ++ [1]) := by
      rw [← List.cons_append, ← List.cons_append, hW]; simp [List.replicate_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hW' ⊢
    rw [hW']
  have e6 : Z ++ [3, 1] ++ W ++ [1] = Z ++ [3, 1] ++ 1 :: encB es0 := by rw [hW]; simp
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e5 e6
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at h4 h5
  rw [e5] at h4
  rw [e6] at h5
  rw [enc_nxt]
  simp only [enc_append, enc_cons, enc_nil, List.append_assoc, List.cons_append, List.nil_append,
    List.singleton_append, List.replicate_succ, List.append_nil] at h1 h2 h3 h4 h5 h6 h7 ⊢
  refine h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans ?_)))))
  exact h7

/-! ## `a` copied past a blank -/

theorem rqLoop (X : List Nat) (hX : W0123 X) : ∀ c j : Nat,
    LL.Reach (hd QSingmaster.«RQ2» (X ++ List.replicate c 3)
        (2 :: (List.replicate j 2 ++ 1 :: 3 :: 1 :: 1 :: 0 :: 3 :: List.replicate j 3)))
      (hd QSingmaster.«RQ2» X
        (2 :: (List.replicate (j + c) 2 ++ 1 :: 3 :: 1 :: 1 :: 0 :: 3 :: List.replicate (j + c) 3))) := by
  intro c
  induction c with
  | zero => intro j; simpa using LTM.Reach.refl LL _
  | succ c ih =>
    intro j
    have h1 := rqStep X c j hX
    have h2 := ih (j + 1)
    rw [show j + 1 + c = j + (c + 1) by omega] at h2
    cnorm
    exact h1.trans h2

theorem copyPhase (R c : Nat) (Y : List Nat) (hY : W13 Y) :
    LL.Reach (hd QSingmaster.«RQ2» (List.replicate R 3 ++ 1 :: (Y ++ 1 :: List.replicate (c + 1) 3)) [1, 3, 1, 1])
      (hdR QSingmaster.«NXE» (List.replicate R 3 ++ [1])
        (Y ++ 1 :: (List.replicate (c + 1) 3 ++ 1 :: 3 :: 1 :: 1 :: 0 :: List.replicate (c + 1) 3 ++ [1]))) := by
  have h1 := rqFirst (List.replicate R 3 ++ 1 :: Y ++ [1]) c (by simp [W13.w0, hY])
  have h2 := rqLoop (List.replicate R 3 ++ 1 :: Y ++ [1]) (by simp [W13.w0, hY]) c 0
  have h3 := rqEnd Y R c hY
  cnorm
  exact h1.trans (h2.trans h3)

/-! ## Every token against the copy -/

/-- One entry against the copy, `j + 1` units of each marked: equal sends it to the record, else
both are restored. -/
theorem cmpLoop (Lf Y : List Nat) (hLf : W123 Lf) (hY : W13 Y) : ∀ p q j : Nat,
    (p ≠ q → LL.Reach (hdR QSingmaster.«E1» (Lf ++ 1 :: List.replicate (j + 1) 2)
        (List.replicate p 3 ++ 1 :: (Y ++ 0 :: (List.replicate q 3 ++ List.replicate (j + 1) 2 ++ [1]))))
      (hdR QSingmaster.«NXE» (Lf ++ 1 :: (List.replicate (j + 1 + p) 3 ++ [1]))
        (Y ++ 0 :: (List.replicate (q + (j + 1)) 3 ++ [1])))) ∧
    (p = q → LL.Reach (hdR QSingmaster.«E1» (Lf ++ 1 :: List.replicate (j + 1) 2)
        (List.replicate p 3 ++ 1 :: (Y ++ 0 :: (List.replicate q 3 ++ List.replicate (j + 1) 2 ++ [1]))))
      (hdR QSingmaster.«RR» [] (Lf ++ 1 :: (List.replicate (j + 1 + p) 2 ++ 1 :: (Y ++ 0 ::
        (List.replicate (q + (j + 1)) 3 ++ [1])))))) := by
  intro p
  induction p with
  | zero =>
    intro q j
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
      have h := cmLess Lf Y j i hLf.w0 hY
      cnorm
      exact h
    · subst hq
      have h := cmEq (Lf ++ [1]) Y j (by simp [hLf]) hY
      cnorm
      exact h
  | succ p ih =>
    intro q j
    cases q with
    | zero =>
      refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
      have h := cmMore Lf Y j p j hLf.w0 hY
      cnorm
      exact h
    | succ q =>
      have h1 := cmStep (Lf ++ 1 :: List.replicate (j + 1) 2) Y p q (j + 1) (by simp [hLf.w0]) hY
      have h2 := ih q (j + 1)
      rw [show j + 1 + 1 + p = j + 1 + (p + 1) by omega, show q + (j + 1 + 1) = q + 1 + (j + 1) by omega] at h2
      refine ⟨fun hq => ?_, fun hq => ?_⟩
      · have := h2.1 (by omega)
        cnorm
        exact h1.trans this
      · have := h2.2 (by omega)
        cnorm
        exact h1.trans this

/-- The compare configuration: `u` units of the record used, `v` left, the tokens `done` behind the
head and `rest` ahead, then the copy of `a`. -/
def cfgC (u v : Nat) (done rest : List Nat) (a : Nat) : ZC :=
  hdR QSingmaster.«NXE» (List.replicate u 2 ++ List.replicate v 3 ++ 1 :: enc done)
    (enc rest ++ 0 :: (List.replicate a 3 ++ [1]))

theorem enc_snoc (l : List Nat) (x : Nat) : enc (l ++ [x]) = enc l ++ List.replicate x 3 ++ [1] := by
  simp [enc_append]

theorem w1_enc (l : List Nat) : W123 (enc l) := (w3_enc l).w

theorem enc_ends (done : List Nat) (hne : done ≠ []) : ∃ W, W13 W ∧ enc done = W ++ [1] := by
  rw [dropLast_snoc done hne]
  exact ⟨enc done.dropLast ++ List.replicate (done.getLast hne) 3, by simp, by simp [enc_append]⟩

/-- A row end. -/
theorem tokZ (u v a : Nat) (done rest : List Nat) :
    LL.Reach (cfgC u v done (0 :: rest) a) (cfgC u v (done ++ [0]) rest a) := by
  unfold cfgC
  rw [enc_snoc]
  have h := nxeM (List.replicate u 2 ++ List.replicate v 3 ++ 1 :: enc done)
    (enc rest ++ 0 :: (List.replicate a 3 ++ [1])) (by simp [(w3_enc done).w0]) (by simp [(w3_enc rest).w0])
  simp only [enc_cons, List.replicate_zero, List.nil_append, List.append_nil, List.append_assoc,
    List.cons_append] at h ⊢
  exact h

/-- A token other than `a`. -/
theorem tokNe (u v a x : Nat) (done rest : List Nat) (hne : done ≠ []) (ha : 1 ≤ a) (hx : x ≠ a) :
    LL.Reach (cfgC u v done (x :: rest) a) (cfgC u v (done ++ [x]) rest a) := by
  cases x with
  | zero => exact tokZ u v a done rest
  | succ p =>
    unfold cfgC
    rw [enc_snoc]
    obtain ⟨q, rfl⟩ : ∃ q, a = q + 1 := ⟨a - 1, by omega⟩
    obtain ⟨W, hW, hWe⟩ := enc_ends done hne
    rw [hWe]
    have h1 := cmFirst (List.replicate u 2 ++ List.replicate v 3 ++ 1 :: (W ++ [1])) (enc rest) p q 0
      (by simp [hW.w0]) (w3_enc rest)
    have h2 := (cmpLoop (List.replicate u 2 ++ List.replicate v 3 ++ 1 :: W) (enc rest)
      (by simp [hW.w]) (w3_enc rest) p q 0).1 (by omega)
    simp only [enc_cons]
    cnorm
    exact h1.trans h2

/-- List normal form, with the encodings unfolded. -/
syntax "lnorm" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| lnorm $[$loc]?) => `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil, List.singleton_append, List.replicate_succ, List.replicate_zero, rep_cons_comm,
      rep_add, Nat.zero_add, Nat.add_zero, enc_nil, enc_cons, enc_snoc] $[$loc]?)

theorem w_one (W D : List Nat) (hWe : enc (0 :: D) = W ++ [1]) (X : List Nat) :
    W ++ 1 :: X = 1 :: (enc D ++ X) := by
  have : W ++ 1 :: X = (W ++ [1]) ++ X := by simp
  rw [this, ← hWe]; simp

/-- The token `a` against the record: `x` the rest of the record after the used units. -/
theorem tokEq (u v a : Nat) (D rest : List Nat) (ha : 1 ≤ a) :
    LL.Reach (cfgC u v (0 :: D) (a :: rest) a)
      (hdR QSingmaster.«RR» [] (List.replicate u 2 ++ List.replicate v 3 ++ 1 :: 1 :: (enc D ++
        List.replicate a 2 ++ 1 :: (enc rest ++ 0 :: (List.replicate a 3 ++ [1]))))) := by
  unfold cfgC
  obtain ⟨q, rfl⟩ : ∃ q, a = q + 1 := ⟨a - 1, by omega⟩
  obtain ⟨W, hW, hWe⟩ := enc_ends (0 :: D) (by simp)
  have h1 := cmFirst (List.replicate u 2 ++ List.replicate v 3 ++ 1 :: 1 :: enc D) (enc rest) q q 0
    (by simp [(w3_enc D).w0]) (w3_enc rest)
  have h2 := (cmpLoop (List.replicate u 2 ++ List.replicate v 3 ++ 1 :: W) (enc rest)
    (by simp [hW.w]) (w3_enc rest) q q 0).2 rfl
  lnorm at h1 h2 ⊢
  simp only [w_one W D hWe] at h2
  exact h1.trans h2

/-- The token `a`, a unit of the record left: it is used. -/
theorem tokUse (u v a : Nat) (D rest : List Nat) (ha : 1 ≤ a) :
    LL.Reach (cfgC u (v + 1) (0 :: D) (a :: rest) a) (cfgC (u + 1) v ((0 :: D) ++ [a]) rest a) := by
  have h1 := tokEq u (v + 1) a D rest ha
  obtain ⟨q, rfl⟩ : ∃ q, a = q + 1 := ⟨a - 1, by omega⟩
  have h2 := rrUse (List.replicate v 3 ++ 1 :: 1 :: (enc D ++ List.replicate (q + 1) 2 ++ 1 ::
    (enc rest ++ 0 :: (List.replicate (q + 1) 3 ++ [1])))) u (by simp [(w3_enc D).w0, (w3_enc rest).w0])
  have h3 := rbWalk (List.replicate u 2 ++ [2]) (List.replicate v 3) (enc D)
    (enc rest ++ 0 :: (List.replicate (q + 1) 3 ++ [1])) q (by simp) (by simp) (w3_enc D)
    (by simp [(w3_enc rest).w0])
  unfold cfgC at h1 ⊢
  lnorm at h1 h2 h3 ⊢
  exact h1.trans (h2.trans h3)

/-- The single step out of the beep state. -/
theorem beepStep (W : List Nat) :
    LL.zstep (hdR QSingmaster.«BEEP» [2] (2 :: W)) = some (hdR QSingmaster.«RB» [2, 2] W) := by
  have h := cstep_zstep (M := LL) (env := [W])
    (c := ⟨QSingmaster.«BEEP», [Item.sym 2].reverse, [.sym 2, .blk 0 .id], false⟩)
    (c' := ⟨QSingmaster.«RB», [Item.sym 2, .sym 2].reverse, [.blk 0 .id], false⟩) (by decide +kernel)
  rw [den_tapeR (A := [2]) (R := 2 :: W) (by osimp) (by osimp),
    den_tapeR (A := [2, 2]) (R := W) (by osimp) (by osimp)] at h
  exact h

/-! ## Runs that may beep -/

/-- `n` steps from `c`, through the beep state too. -/
def zall (L : LTM) (c : ZC) : Nat → Option ZC
  | 0 => some c
  | n + 1 => (zall L c n).bind L.zstep

theorem zall_add (L : LTM) (c : ZC) (a : Nat) :
    ∀ b, zall L c (a + b) = (zall L c a).bind (fun y => zall L y b)
  | 0 => by cases zall L c a <;> rfl
  | b + 1 => by
    show (zall L c (a + b)).bind L.zstep = _
    rw [zall_add L c a b]
    cases zall L c a <;> rfl

theorem zconf_zall (L : LTM) (k : Nat) : ∀ n, L.zconf (k + n) = (L.zconf k).bind (fun y => zall L y n)
  | 0 => by cases L.zconf k <;> rfl
  | n + 1 => by
    show (L.zconf (k + n)).bind L.zstep = _
    rw [zconf_zall L k n]
    cases L.zconf k <;> rfl

theorem zall_of_zrun (L : LTM) : ∀ n c c', L.zrun n c = some c' →
    zall L c n = some c' ∧ ∀ j, j < n → ∃ y, zall L c j = some y ∧ y.q ≠ L.beep
  | 0, c, c', h => by cases h; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, c, c', h => by
    have h' : (if c.q = L.beep then none else (L.zstep c).bind (L.zrun n)) = some c' := h
    by_cases hb : c.q = L.beep
    · rw [ite_eq_left hb] at h'; cases h'
    · rw [ite_eq_right hb] at h'
      cases hs : L.zstep c with
      | none => rw [hs] at h'; cases h'
      | some c1 =>
        rw [hs] at h'
        obtain ⟨e1, e2⟩ := zall_of_zrun L n c1 c' h'
        have e0 : zall L c 1 = some c1 := hs
        refine ⟨?_, fun j hj => ?_⟩
        · rw [Nat.add_comm, zall_add, e0]; exact e1
        · cases j with
          | zero => exact ⟨c, rfl, hb⟩
          | succ j =>
            obtain ⟨y, hy, hyq⟩ := e2 j (by omega)
            exact ⟨y, by rw [Nat.add_comm, zall_add, e0]; exact hy, hyq⟩

/-- `c` runs `n` steps to `c'`, in the beep state before the end iff `b`. -/
def BR (L : LTM) (c : ZC) (n : Nat) (c' : ZC) (b : Prop) : Prop :=
  zall L c n = some c' ∧ ((∃ j, j < n ∧ ∃ y, zall L c j = some y ∧ y.q = L.beep) ↔ b)

theorem BR.refl {L : LTM} {c : ZC} : BR L c 0 c False :=
  ⟨rfl, fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _), False.elim⟩

theorem BR.of_zrun {L : LTM} {c c' : ZC} {n : Nat} (h : L.zrun n c = some c') : BR L c n c' False := by
  obtain ⟨e1, e2⟩ := zall_of_zrun L n c c' h
  refine ⟨e1, fun ⟨j, hj, y, hy, hq⟩ => ?_, False.elim⟩
  obtain ⟨y', hy', hq'⟩ := e2 j hj
  rw [hy] at hy'; cases hy'; exact hq' hq

theorem BR.of_reach {L : LTM} {c c' : ZC} (h : L.Reach c c') : ∃ n, BR L c n c' False :=
  let ⟨n, hn⟩ := h; ⟨n, BR.of_zrun hn⟩

theorem BR.of_reach_pos {L : LTM} {c c' : ZC} (h : L.Reach c c') (hq : c.q ≠ c'.q) :
    ∃ n, 0 < n ∧ BR L c n c' False :=
  let ⟨n, hn, h⟩ := reach_pos h hq; ⟨n, hn, BR.of_zrun h⟩

theorem BR.beep {L : LTM} {c c' : ZC} (hq : c.q = L.beep) (hs : L.zstep c = some c') : BR L c 1 c' True :=
  ⟨hs, fun _ => trivial, fun _ => ⟨0, Nat.zero_lt_one, c, rfl, hq⟩⟩

theorem BR.trans {L : LTM} {c c' c'' : ZC} {n m : Nat} {b b' : Prop} (h1 : BR L c n c' b)
    (h2 : BR L c' m c'' b') : BR L c (n + m) c'' (b ∨ b') := by
  refine ⟨by rw [zall_add, h1.1]; exact h2.1, ⟨?_, ?_⟩⟩
  · rintro ⟨j, hj, y, hy, hq⟩
    by_cases hjn : j < n
    · exact Or.inl (h1.2.1 ⟨j, hjn, y, hy, hq⟩)
    · refine Or.inr (h2.2.1 ⟨j - n, by omega, y, ?_, hq⟩)
      rw [show j = n + (j - n) by omega, zall_add, h1.1] at hy; exact hy
  · rintro (hb | hb)
    · obtain ⟨j, hj, y, hy, hq⟩ := h1.2.2 hb
      exact ⟨j, by omega, y, hy, hq⟩
    · obtain ⟨j, hj, y, hy, hq⟩ := h2.2.2 hb
      exact ⟨n + j, by omega, y, by rw [zall_add, h1.1]; exact hy, hq⟩

theorem BR.congr {L : LTM} {c c' : ZC} {n : Nat} {b b' : Prop} (h : BR L c n c' b) (e : b ↔ b') :
    BR L c n c' b' := ⟨h.1, h.2.trans e⟩

/-! ## Every token -/

/-- The token `a`, no unit of the record left: the record grows, with a beep. -/
theorem tokGrow (u a : Nat) (D rest : List Nat) (ha : 1 ≤ a) :
    ∃ n, BR LL (cfgC (u + 1) 0 (0 :: D) (a :: rest) a) n (cfgC (u + 1 + 1) 0 ((0 :: D) ++ [a]) rest a) True := by
  have h1 := tokEq (u + 1) 0 a D rest ha
  obtain ⟨q, rfl⟩ : ∃ q, a = q + 1 := ⟨a - 1, by omega⟩
  have h2 := rrGrow (1 :: (enc D ++ List.replicate (q + 1) 2 ++ 1 :: (enc rest ++ 0 ::
    (List.replicate (q + 1) 3 ++ [1])))) u (by simp [(w3_enc D).w0, (w3_enc rest).w0])
  have h3 := beepStep (List.replicate u 2 ++ 1 :: 1 :: (enc D ++ List.replicate (q + 1) 2 ++ 1 ::
    (enc rest ++ 0 :: (List.replicate (q + 1) 3 ++ [1]))))
  have h4 := rbWalk [2, 2] (List.replicate u 2) (enc D) (enc rest ++ 0 :: (List.replicate (q + 1) 3 ++ [1]))
    q (by simp) (by simp) (w3_enc D) (by simp [(w3_enc rest).w0])
  unfold cfgC at h1 ⊢
  lnorm at h1 h2 h3 h4 ⊢
  obtain ⟨n1, b1⟩ := BR.of_reach (h1.trans h2)
  obtain ⟨n2, b2⟩ := BR.of_reach h4
  exact ⟨_, ((b1.trans (BR.beep rfl h3)).trans b2).congr (by simp)⟩

/-- All tokens from `rest` on against the copy of `A`: each match uses a unit of the record, or grows
it with a beep. -/
theorem tokLoop (A : Nat) (hA : 1 ≤ A) : ∀ rest D u v, 1 ≤ u + v →
    ∃ n, BR LL (cfgC u v (0 :: D) rest A) n
      (cfgC (u + rest.count A) (v - rest.count A) (0 :: D ++ rest) [] A) (v < rest.count A)
  | [], D, u, v, _ => ⟨0, by
      simp only [List.count_nil, Nat.add_zero, Nat.sub_zero, List.append_nil, Nat.not_lt_zero]
      exact BR.refl⟩
  | x :: rest, D, u, v, huv => by
    by_cases hx : x = A
    · rw [hx, List.count_cons_self]
      cases v with
      | succ v =>
        obtain ⟨n1, b1⟩ := BR.of_reach (tokUse u v A D rest hA)
        obtain ⟨n2, b2⟩ := tokLoop A hA rest (D ++ [A]) (u + 1) v (by omega)
        have e : cfgC (u + 1 + rest.count A) (v - rest.count A) (0 :: (D ++ [A]) ++ rest) [] A =
            cfgC (u + (rest.count A + 1)) (v + 1 - (rest.count A + 1)) (0 :: D ++ A :: rest) [] A := by
          congr 1 <;> first | omega | simp
        rw [← e]
        exact ⟨n1 + n2, (b1.trans b2).congr ⟨fun h => h.elim False.elim (fun h => by omega), fun h => Or.inr (by omega)⟩⟩
      | zero =>
        obtain ⟨u, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
        obtain ⟨n1, b1⟩ := tokGrow u A D rest hA
        obtain ⟨n2, b2⟩ := tokLoop A hA rest (D ++ [A]) (u + 1 + 1) 0 (by omega)
        have e : cfgC (u + 1 + 1 + rest.count A) (0 - rest.count A) (0 :: (D ++ [A]) ++ rest) [] A =
            cfgC (u + 1 + (rest.count A + 1)) (0 - (rest.count A + 1)) (0 :: D ++ A :: rest) [] A := by
          congr 1 <;> first | omega | simp
        rw [← e]
        exact ⟨n1 + n2, (b1.trans b2).congr ⟨fun _ => by omega, fun _ => Or.inl trivial⟩⟩
    · rw [List.count_cons_of_ne hx]
      obtain ⟨n1, b1⟩ := BR.of_reach (tokNe u v A x (0 :: D) rest (by simp) hA hx)
      obtain ⟨n2, b2⟩ := tokLoop A hA rest (D ++ [x]) u v huv
      have e : cfgC (u + rest.count A) (v - rest.count A) (0 :: (D ++ [x]) ++ rest) [] A =
          cfgC (u + rest.count A) (v - rest.count A) (0 :: D ++ x :: rest) [] A := by simp
      rw [← e]
      exact ⟨n1 + n2, (b1.trans b2).congr ⟨fun h => h.elim False.elim id, Or.inr⟩⟩

/-! ## Pascal's triangle -/

theorem choose_zero (n : Nat) : ZC.choose n 0 = 1 := by cases n <;> rfl

theorem choose_succ (n k : Nat) : ZC.choose (n + 1) (k + 1) = ZC.choose n k + ZC.choose n (k + 1) := rfl

theorem choose_gt : ∀ n k, n < k → ZC.choose n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by rw [choose_succ, choose_gt n k (by omega), choose_gt n (k + 1) (by omega)]

theorem choose_self : ∀ n, ZC.choose n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose_succ, choose_self n, choose_gt n (n + 1) (by omega)]

theorem choose_pos : ∀ n k, k ≤ n → 1 ≤ ZC.choose n k
  | n, 0, _ => by rw [choose_zero]; exact Nat.le_refl 1
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, k + 1, h => by rw [choose_succ]; have := choose_pos n k (by omega); omega

theorem choose_one : ∀ n, ZC.choose n 1 = n
  | 0 => rfl
  | n + 1 => by rw [choose_succ, choose_zero, choose_one n]; omega

theorem choose_pred : ∀ n, ZC.choose (n + 1) n = n + 1
  | 0 => rfl
  | n + 1 => by rw [choose_succ, choose_pred n, choose_self]

theorem choose_ge : ∀ n k, 1 ≤ k → k < n → n ≤ ZC.choose n k
  | _, 0, h, _ => absurd h (by omega)
  | 0, _ + 1, _, h => absurd h (by omega)
  | n + 1, k + 1, _, h => by
    rw [choose_succ]
    cases k with
    | zero => rw [choose_zero, choose_one]; omega
    | succ k =>
      have := choose_ge n (k + 1) (by omega) (by omega)
      have := choose_pos n (k + 1 + 1) (by omega)
      omega

/-- An entry `a ≥ 2` of Pascal's triangle lies in rows `0, …, a`. -/
theorem row_le (n k a : Nat) (hk : k ≤ n) (he : ZC.choose n k = a) (ha : 2 ≤ a) : n ≤ a := by
  by_cases h0 : k = 0
  · subst h0; rw [choose_zero] at he; omega
  by_cases hn : k = n
  · subst hn; rw [choose_self] at he; omega
  have := choose_ge n k (by omega) (by omega); omega

/-- `f s, f (s + 1), …, f (s + k - 1)`. -/
def rowF (f : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | s, k + 1 => f s :: rowF f (s + 1) k

theorem rowF_snoc (f : Nat → Nat) : ∀ k s, rowF f s (k + 1) = rowF f s k ++ [f (s + k)]
  | 0, _ => rfl
  | k + 1, s => by
    show f s :: rowF f (s + 1) (k + 1) = (f s :: rowF f (s + 1) k) ++ [f (s + (k + 1))]
    rw [rowF_snoc f k (s + 1), show s + 1 + k = s + (k + 1) by omega]; rfl

theorem rowF_congr {f g : Nat → Nat} : ∀ k s, (∀ i, s ≤ i → f i = g i) → rowF f s k = rowF g s k
  | 0, _, _ => rfl
  | k + 1, s, h => by
    show f s :: rowF f (s + 1) k = g s :: rowF g (s + 1) k
    rw [h s (Nat.le_refl _), rowF_congr k (s + 1) fun i hi => h i (by omega)]

theorem rowF_mem {f : Nat → Nat} {P : Nat → Prop} : ∀ k s, (∀ i, i < s + k → P (f i)) →
    ∀ x ∈ rowF f s k, P x
  | 0, _, _, x, hx => by simp [rowF] at hx
  | k + 1, s, h, x, hx => by
    simp only [rowF, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h s (by omega)
    · exact rowF_mem k (s + 1) (fun i hi => h i (by omega)) x hx

theorem cl_rowF (f : Nat → Nat) : ∀ k s, cl (f s) (rowF f (s + 1) k) = rowF (fun i => f (i - 1) + f i) (s + 1) k
  | 0, _ => rfl
  | k + 1, s => by
    show (f s + f (s + 1)) :: cl (f (s + 1)) (rowF f (s + 1 + 1) k) =
      (f (s + 1 - 1) + f (s + 1)) :: rowF (fun i => f (i - 1) + f i) (s + 1 + 1) k
    rw [cl_rowF f k (s + 1), Nat.add_sub_cancel]

theorem op_snoc : ∀ (l : List Nat) (o x : Nat), op o (l ++ [x]) = x
  | [], _, _ => rfl
  | e :: l, _, x => op_snoc l e x

/-- Row `n` of Pascal's triangle. -/
def pas (n : Nat) : List Nat := rowF (ZC.choose n) 0 (n + 1)

theorem nxt_pas (n : Nat) : nxt (pas n) = pas (n + 1) := by
  have e1 : cl 0 (pas n) = rowF (ZC.choose (n + 1)) 0 (n + 1) := by
    show (0 + ZC.choose n 0) :: cl (ZC.choose n 0) (rowF (ZC.choose n) (0 + 1) n) =
      ZC.choose (n + 1) 0 :: rowF (ZC.choose (n + 1)) (0 + 1) n
    rw [cl_rowF (ZC.choose n) n 0, rowF_congr (g := ZC.choose (n + 1)) n (0 + 1) fun i hi => ?_,
      choose_zero, choose_zero]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [choose_succ, Nat.add_sub_cancel]
  have e2 : op 0 (pas n) = 1 := by unfold pas; rw [rowF_snoc, op_snoc, Nat.zero_add, choose_self]
  unfold nxt; rw [e1, e2]; unfold pas; rw [rowF_snoc (ZC.choose (n + 1)) (n + 1) 0, Nat.zero_add, choose_self]

theorem pas_pos (n : Nat) : ∀ e ∈ pas n, 1 ≤ e :=
  rowF_mem (P := (1 ≤ ·)) _ _ fun i hi => choose_pos n i (by omega)

theorem pas_ne (n : Nat) : pas n ≠ [] := List.cons_ne_nil _ _

theorem pas_last (n : Nat) : pas n = rowF (ZC.choose n) 0 n ++ [1] := by
  unfold pas; rw [rowF_snoc, Nat.zero_add, choose_self]

theorem pas_succ (n : Nat) : pas (n + 1) = rowF (ZC.choose (n + 1)) 0 n ++ [n + 1, 1] := by
  unfold pas; rw [rowF_snoc, rowF_snoc, Nat.zero_add, Nat.zero_add, choose_pred, choose_self]; simp

/-! ## The tokens -/

/-- The tokens of rows `0, …, a`, after the separator `0`; each row is closed by `0`. -/
def toks : Nat → List Nat
  | 0 => [0, 1, 0]
  | a + 1 => toks a ++ pas (a + 1) ++ [0]

/-- The tokens before row `a`. -/
def pre : Nat → List Nat
  | 0 => [0]
  | a + 1 => toks a

theorem toks_eq : ∀ a, toks a = pre a ++ pas a ++ [0]
  | 0 => rfl
  | _ + 1 => rfl

theorem toks_head : ∀ a, ∃ T, toks a = 0 :: T
  | 0 => ⟨_, rfl⟩
  | a + 1 => let ⟨T, h⟩ := toks_head a; ⟨T ++ pas (a + 1) ++ [0], by rw [toks, h]; rfl⟩

theorem pre_shape (R a : Nat) (hR : 1 ≤ R) :
    ∃ Z, W0123 Z ∧ List.replicate R 3 ++ 1 :: enc (pre a) = Z ++ [3, 1, 1] := by
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
  cases a with
  | zero => exact ⟨List.replicate r 3, by simp, by simp [pre, List.replicate_succ']⟩
  | succ a =>
    refine ⟨List.replicate (r + 1) 3 ++ 1 :: (enc (pre a) ++ enc (rowF (ZC.choose a) 0 a)),
      by simp [(w3_enc (pre a)).w0, (w3_enc (rowF (ZC.choose a) 0 a)).w0], ?_⟩
    rw [pre, toks_eq, pas_last]; simp [enc_append]

/-- Round `a`'s start: record `R`, rows `0, …, a`. -/
def cfg (R a : Nat) : ZC := hd QSingmaster.«BL1» (List.replicate R 3 ++ 1 :: enc (toks a)) []

/-- The number of times `v` occurs in rows `0, …, v`. -/
def cnt (v : Nat) : Nat := (toks v).count v

/-- One round: row `a + 1` built, every token compared with `a + 1`; it beeps iff `a + 1` occurs
more often than the record. -/
theorem round (R a : Nat) (hR : 1 ≤ R) :
    ∃ n, 0 < n ∧ BR LL (cfg R a) n (cfg (max R (cnt (a + 1))) (a + 1)) (R < cnt (a + 1)) := by
  obtain ⟨Z, hZ, eZ⟩ := pre_shape R a hR
  obtain ⟨Q, hQ⟩ : ∃ Q, pas (a + 1) = Q ++ [a + 1, 1] := ⟨_, pas_succ a⟩
  obtain ⟨Y', hY', eY'⟩ := enc_ends (toks a ++ Q) (by simp [toks_eq])
  obtain ⟨T, hT⟩ := toks_head (a + 1)
  obtain ⟨Y, hY, eY⟩ := enc_ends (toks (a + 1)) (by rw [hT]; simp)
  have h1 := rowPhase Z hZ (pas a) (pas_pos a) (pas_ne a)
  have h2 := ccWalk (Z ++ [3]) (1 :: 1 :: (enc (pas a) ++ 1 :: enc Q)) a (by simp [hZ]) (by simp)
  have h3 := copyPhase R a Y' hY'
  have h4 := tokZ 0 R (a + 1) [] T
  have e1 : Z ++ [3, 1, 1] ++ enc (pas a) ++ [1] = List.replicate R 3 ++ 1 :: enc (toks a) := by
    rw [List.append_assoc, ← eZ, toks_eq]; simp [enc_append]
  have eT : enc (toks a ++ Q) = enc (pre a) ++ enc (pas a) ++ 1 :: enc Q := by rw [toks_eq]; simp [enc_append]
  rw [eT] at eY'
  have e2 : Z ++ [3] ++ (1 :: 1 :: (enc (pas a) ++ 1 :: enc Q) ++ 3 :: List.replicate a 3) =
      List.replicate R 3 ++ 1 :: (Y' ++ 1 :: List.replicate (a + 1) 3) :=
    calc _ = (Z ++ [3, 1, 1]) ++ (enc (pas a) ++ 1 :: enc Q ++ List.replicate (a + 1) 3) := by lnorm
      _ = List.replicate R 3 ++ 1 :: ((enc (pre a) ++ enc (pas a) ++ 1 :: enc Q) ++ List.replicate (a + 1) 3) := by
        rw [← eZ]; lnorm
      _ = _ := by rw [eY']; lnorm
  have e3 : toks (a + 1) = (toks a ++ Q) ++ [a + 1, 1, 0] := by rw [toks, hQ]; simp
  rw [nxt_pas, e1, hQ] at h1
  rw [e2] at h2
  have e4 : cfgC 0 R [] (0 :: T) (a + 1) = hdR QSingmaster.«NXE» (List.replicate R 3 ++ [1])
      (Y' ++ 1 :: (List.replicate (a + 1) 3 ++ 1 :: 3 :: 1 :: 1 :: 0 :: List.replicate (a + 1) 3 ++ [1])) := by
    unfold cfgC; rw [← hT, e3, enc_append, eT, eY']; lnorm
  rw [e4] at h4
  simp only [enc_append] at h1
  lnorm at h1 h2 h3 h4
  have R1 := h1.trans (h2.trans (h3.trans h4))
  have R1' : LL.Reach (cfg R a) (cfgC 0 R [0] T (a + 1)) := R1
  obtain ⟨n0, hn0, b0⟩ := BR.of_reach_pos R1' (by show QSingmaster.«BL1» ≠ QSingmaster.«NXE»; decide)
  have hc : cnt (a + 1) = T.count (a + 1) := by
    unfold cnt; rw [hT, List.count_cons_of_ne (by omega)]
  obtain ⟨n5, b5⟩ := tokLoop (a + 1) (by omega) T [] 0 R (by omega)
  have h6 := dn Y (0 + T.count (a + 1)) (R - T.count (a + 1)) a hY
  have e6 : cfgC (0 + T.count (a + 1)) (R - T.count (a + 1)) ((0 :: []) ++ T) [] (a + 1) =
      hdR QSingmaster.«NXE» (List.replicate (0 + T.count (a + 1)) 2 ++ (List.replicate (R - T.count (a + 1)) 3 ++
        1 :: (Y ++ [1]))) (0 :: 3 :: (List.replicate a 3 ++ [1])) := by
    unfold cfgC; rw [List.cons_append, List.nil_append, ← hT, eY]; lnorm
  have e7 : max R (cnt (a + 1)) = (0 + T.count (a + 1)) + (R - T.count (a + 1)) := by
    rw [hc, Nat.max_def]; split <;> omega
  have e8 : cfg (max R (cnt (a + 1))) (a + 1) = hd QSingmaster.«BL1» (List.replicate (0 + T.count (a + 1)) 3 ++
      (List.replicate (R - T.count (a + 1)) 3 ++ 1 :: (Y ++ [1]))) [] := by
    unfold cfg; rw [e7, eY, rep_add]; lnorm
  rw [← e6, ← e8] at h6
  obtain ⟨n6, b6⟩ := BR.of_reach h6
  exact ⟨n0 + n5 + n6, by omega, ((b0.trans b5).trans b6).congr (by rw [hc]; simp)⟩

/-! ## The run -/

/-- The macro steps of a run, from per-round runs that may beep. -/
noncomputable def btime (L : LTM) (lay : Nat → ZC) (bad : Nat → Prop)
    (step : ∀ n, ∃ m, 0 < m ∧ BR L (lay n) m (lay (n + 1)) (bad n)) (k0 : Nat) : Nat → Nat
  | 0 => k0
  | n + 1 => btime L lay bad step k0 n + Classical.choose (step n)

theorem macroSim_of_BR (L : LTM) (lay : Nat → ZC) (bad : Nat → Prop) (k0 : Nat)
    (h0 : L.zconf k0 = some (lay 0)) (step : ∀ n, ∃ m, 0 < m ∧ BR L (lay n) m (lay (n + 1)) (bad n)) :
    Nonempty (LMacroSimB bad L) := by
  let T := btime L lay bad step k0
  have hT : ∀ n, T (n + 1) = T n + Classical.choose (step n) := fun n => rfl
  have hT0 : T 0 = k0 := rfl
  have hS := fun n => Classical.choose_spec (step n)
  have mono : ∀ n, T n < T (n + 1) := fun n => by rw [hT]; have := (hS n).1; omega
  have lay_at : ∀ n, L.zconf (T n) = some (lay n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hT, zconf_zall, ih]; exact (hS n).2.1
  have inner : ∀ n j, L.zconf (T n + j) = zall L (lay n) j := fun n j => by rw [zconf_zall, lay_at]; rfl
  have defined : ∀ n j, j ≤ Classical.choose (step n) → ∃ y, zall L (lay n) j = some y := by
    intro n j hj
    have := (hS n).2.1
    rw [show Classical.choose (step n) = j + (Classical.choose (step n) - j) by omega, zall_add] at this
    cases e : zall L (lay n) j with
    | none => rw [e] at this; cases this
    | some y => exact ⟨y, rfl⟩
  have total : ∀ k, ∃ y, L.zconf k = some y := by
    intro k
    by_cases hk : T 0 ≤ k
    · obtain ⟨n, -, h1, h2⟩ := time_interval T mono 0 k hk
      obtain ⟨y, hy⟩ := defined n (k - T n) (by rw [hT] at h2; omega)
      exact ⟨y, by rw [show k = T n + (k - T n) by omega, inner]; exact hy⟩
    · exact zconf_pre' L k (k0 - k) (lay 0) (by rw [show k + (k0 - k) = k0 by omega]; exact h0)
  refine ⟨{ time := T, mono := mono, total := fun k => ?_, beeps := fun n => ?_ }⟩
  · obtain ⟨y, hy⟩ := total k
    obtain ⟨c, hc, -⟩ := zconf_rel L k y hy
    exact ⟨c, hc⟩
  · have hbr := (hS n).2
    constructor
    · rintro ⟨k, h1, h2, c, hc, hq⟩
      obtain ⟨y, hy⟩ := total k
      obtain ⟨c', hc', hr⟩ := zconf_rel L k y hy
      rw [hc] at hc'
      cases hc'
      refine hbr.2.1 ⟨k - T n, by rw [hT] at h2; omega, y, ?_, by rw [← hr.q]; exact hq⟩
      rw [← inner, show T n + (k - T n) = k by omega]; exact hy
    · intro hb
      obtain ⟨j, hj, y, hy, hq⟩ := hbr.2.2 hb
      rw [← inner] at hy
      obtain ⟨c, hc, hr⟩ := zconf_rel L _ y hy
      exact ⟨T n + j, by omega, by rw [hT]; omega, c, hc, by rw [hr.q]; exact hq⟩

/-- The record before round `n`. -/
def rec : Nat → Nat
  | 0 => 1
  | n + 1 => max (rec n) (cnt (n + 1))

/-- Round `n` beeps. -/
def bad (n : Nat) : Prop := rec n < cnt (n + 1)

theorem rec_pos : ∀ n, 1 ≤ rec n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (rec_pos n) (Nat.le_max_left _ _)

theorem simB : Nonempty (LMacroSimB bad LL) := by
  obtain ⟨m, hm⟩ : LL.Reach ⟨0, blank, blank⟩ (cfg 1 0) := init
  exact macroSim_of_BR LL (fun n => cfg (rec n) n) bad (0 + m) (zconf_add LL 0 m rfl hm).1
    fun n => round (rec n) n (rec_pos n)

/-! ## Singmaster's conjecture -/

/-- The pairs `(n, k)`, `s ≤ k < s + j`, with `C(n, k) = v`. -/
def hits (v n : Nat) : Nat → Nat → List (Nat × Nat)
  | _, 0 => []
  | s, j + 1 => (if ZC.choose n s = v then [(n, s)] else []) ++ hits v n (s + 1) j

theorem hits_count (v n : Nat) : ∀ j s, (rowF (ZC.choose n) s j).count v = (hits v n s j).length
  | 0, _ => rfl
  | j + 1, s => by
    rw [rowF, hits, List.count_cons, hits_count v n j (s + 1), List.length_append]
    by_cases h : ZC.choose n s = v <;> simp [h, Nat.add_comm]

theorem mem_hits (v n : Nat) : ∀ j s x y,
    (x, y) ∈ hits v n s j ↔ x = n ∧ s ≤ y ∧ y < s + j ∧ ZC.choose n y = v
  | 0, s, x, y => by
    simp only [hits, List.not_mem_nil, false_iff]
    rintro ⟨-, h1, h2, -⟩
    omega
  | j + 1, s, x, y => by
    have e : (x, y) ∈ (if ZC.choose n s = v then [(n, s)] else []) ↔ ZC.choose n s = v ∧ x = n ∧ y = s := by
      split <;> simp [*]
    rw [hits, List.mem_append, e, mem_hits v n j (s + 1) x y]
    constructor
    · rintro (⟨h, rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨rfl, Nat.le_refl _, by omega, h⟩
      · exact ⟨h1, by omega, by omega, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases hy : y = s
      · subst hy; exact Or.inl ⟨h4, h1, rfl⟩
      · exact Or.inr ⟨h1, by omega, by omega, h4⟩

theorem hits_nodup (v n : Nat) : ∀ j s, (hits v n s j).Nodup
  | 0, _ => List.nodup_nil
  | j + 1, s => by
    refine List.nodup_append.2 ⟨by split <;> simp, hits_nodup v n j (s + 1), ?_⟩
    rintro ⟨x, y⟩ ha ⟨x', y'⟩ hb he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    split at ha
    · simp only [List.mem_singleton, Prod.mk.injEq] at ha
      obtain ⟨-, hy⟩ := ha
      obtain ⟨-, h, -⟩ := (mem_hits v n j (s + 1) x y).1 hb
      omega
    · simp at ha

/-- The pairs `(n, k)`, `k ≤ n ≤ a`, with `C(n, k) = v`. -/
def PL (v : Nat) : Nat → List (Nat × Nat)
  | 0 => hits v 0 0 1
  | a + 1 => PL v a ++ hits v (a + 1) 0 (a + 2)

theorem mem_PL (v : Nat) : ∀ a x y, (x, y) ∈ PL v a ↔ x ≤ a ∧ y ≤ x ∧ ZC.choose x y = v
  | 0, x, y => by
    rw [PL, mem_hits]
    constructor
    · rintro ⟨rfl, -, h, h'⟩
      exact ⟨Nat.le_refl _, by omega, h'⟩
    · rintro ⟨h1, h2, h3⟩
      obtain rfl : x = 0 := by omega
      exact ⟨rfl, Nat.zero_le _, by omega, h3⟩
  | a + 1, x, y => by
    rw [PL, List.mem_append, mem_PL v a, mem_hits]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨rfl, -, h, h'⟩)
      · exact ⟨by omega, h2, h3⟩
      · exact ⟨Nat.le_refl _, by omega, h'⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hx : x = a + 1
      · subst hx; exact Or.inr ⟨rfl, Nat.zero_le _, by omega, h3⟩
      · exact Or.inl ⟨by omega, h2, h3⟩

theorem PL_nodup (v : Nat) : ∀ a, (PL v a).Nodup
  | 0 => hits_nodup v 0 1 0
  | a + 1 => by
    refine List.nodup_append.2 ⟨PL_nodup v a, hits_nodup v (a + 1) (a + 2) 0, ?_⟩
    rintro ⟨x, y⟩ h1 ⟨x', y'⟩ h2 he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h1, -⟩ := (mem_PL v a x y).1 h1
    obtain ⟨h2, -⟩ := (mem_hits v (a + 1) (a + 2) 0 x y).1 h2
    omega

theorem count_toks (v : Nat) (hv : 1 ≤ v) : ∀ a, (toks a).count v = (PL v a).length
  | 0 => by
    have z : [0].count v = 0 := List.count_eq_zero.2 (by simp; omega)
    rw [toks_eq, List.count_append, List.count_append, show pre 0 = [0] from rfl, z, pas, hits_count]
    simp [PL]
  | a + 1 => by
    have z : [0].count v = 0 := List.count_eq_zero.2 (by simp; omega)
    rw [toks, List.count_append, List.count_append, z, count_toks v hv a, pas, hits_count, PL,
      List.length_append, Nat.add_zero]

theorem len_le : ∀ (S L : List (Nat × Nat)), S.Nodup → (∀ p ∈ S, p ∈ L) → S.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | p :: S, L, hS, h => by
    have hS' := List.nodup_cons.1 hS
    have hp : p ∈ L := h p (by simp)
    have := len_le S (L.erase p) hS'.2 fun q hq =>
      (List.mem_erase_of_ne fun e => hS'.1 (by rw [← e]; exact hq)).2 (h q (by simp [hq]))
    rw [List.length_erase_of_mem hp] at this
    have := List.length_pos_of_mem hp
    simp only [List.length_cons]
    omega

theorem bound_iff : ZC.Singmaster ↔ ∃ B, ∀ v, 2 ≤ v → cnt v ≤ B := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun v hv => ?_⟩
    rw [cnt, count_toks v (by omega)]
    refine hB v hv (PL v v) (PL_nodup v v) fun p hp => ?_
    obtain ⟨x, y⟩ := p
    obtain ⟨-, h2, h3⟩ := (mem_PL v v x y).1 hp
    exact ⟨h2, h3⟩
  · rintro ⟨B, hB⟩
    refine ⟨B, fun a ha S hS hp => Nat.le_trans (len_le S (PL a a) hS fun p h => ?_) ?_⟩
    · obtain ⟨x, y⟩ := p
      obtain ⟨h1, h2⟩ := hp (x, y) h
      exact (mem_PL a a x y).2 ⟨row_le x y a h1 h2 ha, h1, h2⟩
    · have := hB a ha
      rwa [cnt, count_toks a (by omega)] at this

theorem rec_mono (n : Nat) : ∀ k, rec n ≤ rec (n + k)
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (rec_mono n k) (Nat.le_max_left _ _)

theorem quasi_iff : (∃ N, ∀ n, N ≤ n → ¬ bad n) ↔ ∃ B, ∀ v, 2 ≤ v → cnt v ≤ B := by
  constructor
  · rintro ⟨N, hN⟩
    have stay : ∀ k, rec (N + k) = rec N := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have h := hN (N + k) (by omega)
        simp only [bad] at h
        show max (rec (N + k)) (cnt (N + k + 1)) = rec N
        rw [Nat.max_def]; split <;> omega
    refine ⟨rec N, fun v hv => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, v = m + 1 := ⟨v - 1, by omega⟩
    have h1 : cnt (m + 1) ≤ rec (m + 1) := Nat.le_max_right _ _
    by_cases hm : m + 1 ≤ N
    · have := rec_mono (m + 1) (N - (m + 1))
      rw [show m + 1 + (N - (m + 1)) = N by omega] at this
      omega
    · have := stay (m + 1 - N)
      rw [show N + (m + 1 - N) = m + 1 by omega] at this
      omega
  · rintro ⟨B, hB⟩
    refine Classical.byContradiction fun hc => ?_
    have often : ∀ N, ∃ n, N ≤ n ∧ bad n := fun N =>
      Classical.byContradiction fun h => hc ⟨N, fun n hn hb => h ⟨n, hn, hb⟩⟩
    have bnd : ∀ n, rec n ≤ 1 + cnt 1 + B := by
      intro n
      induction n with
      | zero => show 1 ≤ _; omega
      | succ n ih =>
        show max (rec n) (cnt (n + 1)) ≤ _
        have : cnt (n + 1) ≤ 1 + cnt 1 + B := by
          by_cases h : n = 0
          · subst h; show cnt 1 ≤ _; omega
          · have := hB (n + 1) (by omega); omega
        rw [Nat.max_def]; split <;> omega
    have grow : ∀ t, ∃ n, t ≤ rec n := by
      intro t
      induction t with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ t ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, hm, hb⟩ := often n
        have h1 := rec_mono n (m - n)
        rw [show n + (m - n) = m by omega] at h1
        have h2 : cnt (m + 1) ≤ rec (m + 1) := Nat.le_max_right _ _
        exact ⟨m + 1, by unfold bad at hb; omega⟩
    obtain ⟨n, hn⟩ := grow (2 + cnt 1 + B)
    have := bnd n
    omega

end ZP.SM

namespace ZC

theorem singmasterQuasihalts_iff : Quasihalts singmasterMachine ↔ Singmaster := by
  obtain ⟨S⟩ := ZP.SM.simB
  exact (quasihalts_iff _).trans ((ZP.quasihalts_iff_of_macroSimB
    (ZP.Cert.macroSimB_of_logic ZP.singmasterCert ZP.singmasterCert_ok S)).trans
      (ZP.SM.quasi_iff.trans ZP.SM.bound_iff.symm))

end ZC
