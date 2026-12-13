import TerminalWords
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace TernaryColor

def touch (v : Nat) (e : Nat × Nat) := (v == e.1 || v == e.2)
def degree (es : Graph) (v : Nat) := es.countP (touch v)
def trim (es : Graph) (v : Nat) := es.filter (fun e => !(touch v e))
def banned (es : Graph) (v : Nat) (w : Word) :=
  (es.filter (touch v)).map fun e => w (if e.1 = v then e.2 else e.1)

theorem trimmed (es : Graph) (v : Nat) :
    (trim es v).length + degree es v = es.length := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    unfold trim degree at *
    cases h : touch v a <;> simp [h,List.countP_cons] <;> omega

theorem mem_trim {es : Graph} {e : Nat × Nat} {v : Nat} :
    e ∈ trim es v ↔ e ∈ es ∧ e.1 ≠ v ∧ e.2 ≠ v := by
  simp [trim,touch,ne_comm]

variable {vs : List Nat} {es : Graph} {v : Nat} {bad : Row}

theorem Fits.trimmed (h : Fits vs es) (v : Nat) : Fits (vs.erase v) (trim es v) := by
  refine ⟨h.1.erase _,fun i hi => h.2.1 i (List.mem_of_mem_erase hi),?_⟩
  intro e he
  obtain ⟨m,a,b⟩ := mem_trim.mp he
  rw [List.mem_erase_of_ne a,List.mem_erase_of_ne b]
  exact h.2.2 _ m

theorem legal_put (h : Fits vs es) (w : Word) (v : Nat) (c : Color) :
    legal es (put w v c) = true ↔ legal (trim es v) w = true ∧ c ∉ banned es v w := by
  rw [legal_iff, legal_iff]
  constructor
  · intro ok
    constructor
    · intro e he
      obtain ⟨m,a,b⟩ := mem_trim.mp he
      simpa [put,a,b] using ok _ m
    · intro mem
      obtain ⟨⟨a,b⟩,e,rfl⟩ := List.mem_map.mp mem
      obtain ⟨m,hit⟩ := List.mem_filter.mp e
      have ne : a ≠ b := (h.2.2 _ m).1
      have x := ok _ m
      simp only [touch,Bool.or_eq_true,beq_iff_eq] at hit
      rcases hit with rfl|rfl <;> simp [put,ne,Ne.symm ne] at x
  · rintro ⟨ok,free⟩ e he
    have ne := (h.2.2 _ he).1
    have no (hit : touch v e = true) : w (if e.1=v then e.2 else e.1) ≠ c :=
      fun equal => free (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,hit⟩,equal⟩)
    by_cases a : e.1=v
    · subst v
      simpa [put,Ne.symm ne] using Ne.symm (no (by simp [touch]))
    by_cases b : e.2=v
    · subst v
      simpa [put,ne] using no (by simp [touch])
    simpa [put,a,b] using ok e (mem_trim.mpr ⟨he,a,b⟩)

theorem available (cs : List Color) (bound : cs.length ≤ 2) : ∃ c : Color, c ∉ cs := by
  cases cs with
  | nil => exact ⟨0,by simp⟩
  | cons a cs =>
    cases cs with
    | nil => exact (by decide : ∀ a : Color, ∃ c : Color, c ∉ [a]) a
    | cons b cs =>
      have : cs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at bound; omega)
      subst cs
      exact (by decide : ∀ a b : Color, ∃ c : Color, c ∉ [a,b]) a b

theorem peel (h : Fits vs es) (m : v ∈ vs) (bound : degree es v ≤ 2) (r : Row) :
    0 < count vs es r ↔ 0 < count (vs.erase v) (trim es v) r := by
  unfold count
  rw [extend_perm (List.perm_cons_erase m),extend,List.countP_pos_iff,List.countP_pos_iff]
  constructor
  · rintro ⟨w,mem,ok⟩
    obtain ⟨f,hf,a⟩ := List.mem_flatMap.mp mem
    refine ⟨f,hf,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl <;> exact ((legal_put h _ _ _).mp ok).1
  · rintro ⟨f,hf,ok⟩
    have size : (banned es v f).length = degree es v := by
      simp [banned,degree,List.countP_eq_length_filter]
    obtain ⟨c,free⟩ := available _ (size ▸ bound : (banned es v f).length ≤ 2)
    refine ⟨put f v c, List.mem_flatMap.mpr ⟨f,hf,?_⟩, (legal_put h _ _ _).mpr ⟨ok,free⟩⟩
    rcases (by decide : ∀ x : Color, x=0 ∨ x=1 ∨ x=2) c with rfl|rfl|rfl <;> simp

theorem Decision.peel (ok : Decision vs es bad) (h : Fits vs es) (m : v ∈ vs)
    (bound : degree es v ≤ 2) : Decision (vs.erase v) (trim es v) bad :=
  fun r => (TernaryColor.peel h m bound r).symm.trans (ok r)

def choices (cs : List Color) := ([0,1,2] : List Color).countP (fun c => decide (c ∉ cs))

theorem choices_low (cs : List Color) (bound : cs.length ≤ 1) :
    choices cs = 3 - cs.length := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    have : cs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at bound; omega)
    subst cs
    exact (by decide : ∀ c : Color, choices [c] = 3 - [c].length) c

theorem factor (h : Fits vs es) (m : v ∈ vs) (bound : degree es v ≤ 1) (r : Row) :
    count vs es r = (3 - degree es v) * count (vs.erase v) (trim es v) r := by
  unfold count
  rw [extend_perm (List.perm_cons_erase m),extend]
  generalize extend (vs.erase v) (base r) = xs
  induction xs with
  | nil => simp
  | cons f xs ih =>
    rw [List.flatMap_cons,List.countP_append,ih,List.countP_cons (p:=legal (trim es v)),Nat.mul_add]
    rw [Nat.add_comm]
    congr 1
    have size : (banned es v f).length = degree es v := by
      simp [banned,degree,List.countP_eq_length_filter]
    have choices' := choices_low (banned es v f) (by omega)
    rw [size] at choices'
    cases ok : legal (trim es v) f
    · simp [List.countP_cons,legal_put h,ok]
    · simpa [choices,List.countP_cons,legal_put h,ok] using choices'

end TernaryColor
