import Std
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace TernaryColor

abbrev Color := Fin 3
abbrev Word := Nat → Color
abbrev Graph := List (Nat × Nat)
abbrev Row := Bool × Bool × Bool

def rows : List Row := [ (false,false,false), (false,false,true),
  (false,true,false), (false,true,true), (true,false,false), (true,false,true),
  (true,true,false), (true,true,true) ]

def bit (a : Bool) : Color := if a then 1 else 0

def base (r : Row) : Word
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => bit r.1
  | 4 => bit r.2.1
  | 5 => bit r.2.2
  | _ => 0

def put (w : Word) (v : Nat) (c : Color) : Word := fun i => if i = v then c else w i

def extend : List Nat → Word → List Word
  | [], w => [w]
  | v::vs, w => (extend vs w).flatMap fun f => [put f v 0, put f v 1, put f v 2]

def legal (es : Graph) (w : Word) := es.all fun e => w e.1 != w e.2

def count (vs : List Nat) (es : Graph) (r : Row) :=
  (extend vs (base r)).countP (legal es)

def Fits (vs : List Nat) (es : Graph) : Prop :=
  vs.Nodup ∧ (∀ i ∈ vs, 6 ≤ i) ∧
  ∀ e ∈ es, e.1 ≠ e.2 ∧ (e.1 < 6 ∨ e.1 ∈ vs) ∧ (e.2 < 6 ∨ e.2 ∈ vs)

def Decision (vs : List Nat) (es : Graph) (bad : Row) : Prop :=
  ∀ r, 0 < count vs es r ↔ r ≠ bad

def Uniform (vs : List Nat) (es : Graph) (bad : Row) (d : Nat) : Prop :=
  0 < d ∧ ∀ r, count vs es r = if r = bad then 0 else d

theorem Uniform.decision {vs : List Nat} {es : Graph} {bad : Row} {d : Nat}
    (h : Uniform vs es bad d) : Decision vs es bad := by
  intro r
  rw [h.2]
  split <;> simp_all [h.1]

theorem legal_iff (es : Graph) (f : Word) :
    legal es f = true ↔ ∀ e ∈ es, f e.1 ≠ f e.2 := by simp [legal]

theorem movable {vs : List Nat} {w f : Word} :
    f ∈ extend vs w ↔ ∀ i, i ∉ vs → f i = w i := by
  induction vs generalizing f with
  | nil =>
    simp [extend]
    exact ⟨by rintro rfl i; rfl, fun h => funext h⟩
  | cons v vs ih =>
    rw [extend,List.mem_flatMap]
    constructor
    · rintro ⟨g, hg, mem⟩ i hi
      simp only [List.mem_cons,not_or] at hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> simp [put,hi.1,ih.mp hg i hi.2]
    · intro h
      refine ⟨put f v (w v),ih.mpr ?_,?_⟩
      · intro i hi
        by_cases e : i=v
        · simp [put,e]
        · simp [put,e,h i (by simp [e,hi])]
      · have eq : f = put (put f v (w v)) v (f v) := by
          funext i
          by_cases e : i=v <;> simp [put,e]
        have c : f v = 0 ∨ f v = 1 ∨ f v = 2 := (by decide : ∀ c : Color, c=0 ∨ c=1 ∨ c=2) _
        rcases c with a|a|a <;> rw [a] at eq <;> simp only [List.mem_cons]
        · exact Or.inl eq
        · exact Or.inr (Or.inl eq)
        · exact Or.inr (Or.inr (Or.inl eq))

theorem exists_color (vs : List Nat) (es : Graph) (r : Row) :
    0 < count vs es r ↔ ∃ w : Word, (∀ i, i ∉ vs → w i = base r i) ∧
      ∀ e ∈ es, w e.1 ≠ w e.2 := by
  simp only [count,List.countP_pos_iff,movable,legal_iff]

theorem extend_perm {vs us : List Nat} (h : vs.Perm us) (f : Word → Bool) (w : Word) :
    (extend vs w).countP f = (extend us w).countP f := by
  induction h generalizing f with
  | nil => rfl
  | cons v _ ih =>
    rw [extend,extend,List.countP_flatMap,List.countP_flatMap]
    simp only [Function.comp_def,List.countP_cons,List.countP_nil]
    have split (xs : List Word) :
        (xs.map (fun x => ((0 + (if f (put x v 2) then 1 else 0)) +
          (if f (put x v 1) then 1 else 0)) + (if f (put x v 0) then 1 else 0))).sum =
        xs.countP (fun x => f (put x v 2)) + xs.countP (fun x => f (put x v 1)) +
        xs.countP (fun x => f (put x v 0)) := by
      induction xs <;> simp only [List.map_nil,List.sum_nil,List.countP_nil,List.map_cons,
        List.sum_cons,List.countP_cons, *] <;> omega
    rw [split,split,ih,ih,ih]
  | swap a b vs =>
    by_cases h : a=b
    · subst a; rfl
    have commute (x : Word) (c d : Color) : put (put x a c) b d = put (put x b d) a c := by
      funext i
      by_cases e : i=a
      · subst i; simp [put,h]
      · simp [put,e]
    rw [extend,extend,extend,extend,List.flatMap_assoc,List.flatMap_assoc,
      List.countP_flatMap,List.countP_flatMap]
    congr 2
    funext x
    simp only [Function.comp_def,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.cons_append,List.nil_append,List.countP_cons,List.countP_nil,commute]
    omega
  | trans _ _ left right => exact (left f).trans (right f)

end TernaryColor
