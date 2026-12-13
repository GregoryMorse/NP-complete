import TerminalCanonical
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace TernaryColor

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def pool (n : Nat) : Graph :=
  (slots n).flatMap fun j => (List.range j).map fun i => (i,j)

/-- Bit i of the result indicates compatibility with graph i.
    The left half omits the next edge. The right half includes it. -/
def compatible (w : Word) : Graph → Nat
  | [] => 1
  | e::tail =>
    let m := compatible w tail
    if w e.1 == w e.2 then m else m ||| (m <<< (2^tail.length))

def someWord (g : Graph) (ws : List Word) :=
  ws.foldr (fun w z => compatible w g ||| z) 0

def possible (n : Nat) (r : Row) := someWord (pool n) (extend (slots n) (base r))

def allOthers (n : Nat) (b : Row) :=
  (rows.filter (fun r => r != b)).foldr (fun r z => possible n r &&& z) ((1 <<< (2^(pool n).length))-1)

def covers (n : Nat) (b : Row) := allOthers n b &&& possible n b == allOthers n b

theorem in_pool {n : Nat} {e : Nat × Nat} :
    e ∈ pool n ↔ e.1 < e.2 ∧ 6 ≤ e.2 ∧ e.2 < 6+n := by
  rcases e with ⟨i,j⟩
  simp [pool,List.mem_flatMap,slot_mem]
  grind

def code (es : Graph) : Graph → Nat
  | [] => 0
  | e::tail => code es tail + if e ∈ es then 2^tail.length else 0

theorem code_size (es g : Graph) : code es g < 2^g.length := by
  induction g with
  | nil => simp [code]
  | cons e t ih =>
    rw [code,List.length_cons,Nat.pow_succ]
    split <;> omega

theorem bounded (w : Word) (g : Graph) (i : Nat) (outside : 2^g.length ≤ i) :
    (compatible w g).testBit i = false := by
  induction g generalizing i with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero] at outside
    have := Nat.pow_lt_pow_right (a:=2) (m:=0) (n:=i) (by decide) (by omega)
    exact Nat.testBit_lt_two_pow this
  | cons e t ih =>
    rw [List.length_cons,Nat.pow_succ] at outside
    simp only [compatible]
    split
    · exact ih i (by omega)
    · rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih i (by omega),ih (i-2^t.length) (by omega)]
      simp

theorem bit_compatible (w : Word) (es g : Graph) :
    (compatible w g).testBit (code es g) = true ↔ ∀ e ∈ g, e ∈ es → w e.1 ≠ w e.2 := by
  induction g with
  | nil => simp [compatible,code]
  | cons e t ih =>
    have small := code_size es t
    rw [List.forall_mem_cons,←ih,compatible,code]
    by_cases mem : e ∈ es
    · have off := bounded w t (code es t + 2^t.length) (by omega)
      by_cases x : w e.1 = w e.2
      · simp [x,mem,off]
      · simp [x,mem,off,Nat.testBit_or,Nat.testBit_shiftLeft]
    · have le : ¬code es t ≥ 2^t.length := by omega
      by_cases x : w e.1 = w e.2 <;> simp [mem,x,Nat.testBit_or,Nat.testBit_shiftLeft,le]

theorem bit_words (g : Graph) (ws : List Word) (j : Nat) :
    (someWord g ws).testBit j = true ↔ ∃ w ∈ ws, (compatible w g).testBit j = true := by
  induction ws with
  | nil => simp [someWord]
  | cons f ws ih =>
    simp only [someWord,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,List.exists_mem_cons] at *
    rw [ih]; simp

theorem bit_possible {n : Nat} {es : Graph} (h : Simple n es) (r : Row) :
    (possible n r).testBit (code es (pool n)) = true ↔ 0 < count (slots n) es r := by
  simp only [possible,bit_words,bit_compatible,count,List.countP_pos_iff,legal_iff]
  constructor
  · rintro ⟨w,mem,ok⟩
    exact ⟨w,mem,fun e m => ok e (in_pool.mpr (h.2 _ m)) m⟩
  · rintro ⟨w,mem,ok⟩
    exact ⟨w,mem,fun e _ m => ok e m⟩

theorem mask_impossible {n : Nat} {b : Row} (proof : covers n b = true)
    (es : Graph) (h : Simple n es) (ok : Decision (slots n) es b) : False := by
  let j := code es (pool n)
  have hits (rs : List Row) (all : ∀ r ∈ rs, r ≠ b) :
      (rs.foldr (fun r z => possible n r &&& z) ((1 <<< (2^(pool n).length))-1)).testBit j = true := by
    induction rs with
    | nil =>
      simp only [List.foldr_nil,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (code_size es (pool n))
    | cons r rs ih =>
      rw [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(bit_possible h r).mpr ((ok _).mpr (all r (by simp))),
        ih (fun x mem => all x (List.mem_cons_of_mem _ mem))⟩
  have yes : (allOthers n b).testBit j = true :=
    hits _ (fun _ m => by simpa using (List.mem_filter.mp m).2)
  have bad := congrArg (fun x : Nat => x.testBit j) (eq_of_beq proof)
  simp only [Nat.testBit_and,yes,Bool.true_and] at bad
  exact (ok b).mp ((bit_possible h b).mp bad) rfl

theorem three0 : covers 3 (false,false,false) = true := by decide +kernel
theorem three1 : covers 3 (false,false,true) = true := by decide +kernel

theorem impossible_three {vs : List Nat} {es : Graph} {b : Row}
    (h : Fits vs es) (ok : Decision vs es b) (len : vs.length=3) : False := by
  have table : covers 3 (orient b b) = true := by
    rcases canonical b with a|a
    · rw [a]; exact three0
    · rw [a]; exact three1
  exact mask_impossible table _ (len ▸ simple_clean h b) (ok.canonical h len)

theorem vertex_minimum {vs : List Nat} {es : Graph} {b : Row}
    (h : Fits vs es) (ok : Decision vs es b) : 4 ≤ vs.length := by
  have pad (m : Nat) (xs : List Nat) (fit : Fits xs es) (works : Decision xs es b)
      (length : xs.length+m=3) : False := by
    induction m generalizing xs with
    | zero => exact impossible_three fit works (by omega)
    | succ m ih =>
      obtain ⟨v,f,mul⟩ := fresh fit
      exact ih _ f (fun r => by rw [mul,←works]; omega) (by simp; omega)
  apply Nat.le_of_not_gt
  intro small
  exact pad (3-vs.length) _ h ok (by omega)

end TernaryColor
