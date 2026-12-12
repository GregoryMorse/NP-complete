import OptionalCount
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OptionalBlocks
open OptionalTape

variable {n : Nat}
abbrev Row (n : Nat) := List (Literal n)

def hitsIn (w : Fin n → Bool) (xs : Row n) := (xs.filter (fun x => x.eval w)).length
def mass (w : Fin n → Bool) (rows : List (Row n)) := (rows.map (hitsIn w)).prod

theorem indexed (m : Nat) (q : Fin m → Nat) :
    PrivateBlocks.product m q=((List.finRange m).map q).prod := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [PrivateBlocks.product,ih,List.finRange_succ_last,List.map_append,List.prod_append]
    simp only [List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      Nat.mul_one,Nat.mul_comm]

theorem positions {A : Type} (xs : List A) : (List.finRange xs.length).map xs.get=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (List.finRange (xs.length+1)).map (x::xs).get=_
    rw [List.finRange_succ,List.map_cons,List.map_map]
    exact congrArg (List.cons x) ih

theorem source_mass (f : CNF) (w : Fin f.n → Bool) : weight f w=mass w f.clauses := by
  rw [product_formula,indexed]
  have atRow (c : Fin f.clauses.length) :
      ((List.finRange (f.clauses.get c).length).filter
        (fun i => (PortTape.literal_at f c i).eval w)).length=hitsIn w (f.clauses.get c) := by
    have eq := congrArg (hitsIn w) (positions (f.clauses.get c))
    rw [hitsIn,List.filter_map,List.length_map] at eq
    exact eq
  have eq := congrArg (mass w) (positions f.clauses)
  rw [mass,List.map_map] at eq
  simp only [atRow]
  exact eq

def neg (a : Literal n) : Literal n := ⟨a.index,!a.positive⟩

theorem neg_eval (a : Literal n) (w : Fin n → Bool) : (neg a).eval w=(!(a.eval w)) := by
  cases h : a.positive <;> simp [neg,Literal.eval,h]

def excludes (a : Literal n) (xs : Row n) := xs.map (fun x => [neg a,neg x])

def pairs : Row n → List (Row n)
  | [] => []
  | a::xs => excludes a xs ++ pairs xs

def block (xs : Row n) := xs :: pairs xs

theorem plus (w : Fin n → Bool) (a b : List (Row n)) :
    mass w (a++b)=mass w a * mass w b := by simp [mass]

theorem step (w : Fin n → Bool) (a : Literal n) (xs : Row n) :
    mass w (excludes a xs) = if a.eval w then
      (if hitsIn w xs=0 then 1 else 0) else 2^(xs.length-hitsIn w xs) := by
  induction xs with
  | nil => simp [excludes,mass,hitsIn]
  | cons x xs ih =>
    have le : hitsIn w xs≤xs.length := List.length_filter_le _ _
    have head : mass w (excludes a (x::xs)) =
        hitsIn w [neg a,neg x] * mass w (excludes a xs) := by simp [mass,excludes]
    rw [head,ih]
    cases ha : a.eval w <;> cases hx : x.eval w <;>
      simp [hitsIn,neg_eval,ha,hx]
    change 2 * 2^(xs.length-hitsIn w xs) = 2^(xs.length+1-hitsIn w xs)
    rw [show xs.length+1-hitsIn w xs=xs.length-hitsIn w xs+1 by omega,Nat.pow_succ,Nat.mul_comm]

def triangle (k : Nat) := k*(k-1)/2

theorem more (k : Nat) : triangle (k+1)=k+triangle k := by
  unfold triangle
  cases k with
  | zero => decide
  | succ k =>
    simp only [Nat.succ_sub_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem pair_mass (w : Fin n → Bool) (xs : Row n) :
    mass w (pairs xs) = if hitsIn w xs≤1 then 2^triangle (xs.length-hitsIn w xs) else 0 := by
  induction xs with
  | nil => simp [mass,pairs,hitsIn,triangle]
  | cons a xs ih =>
    have le : hitsIn w xs≤xs.length := List.length_filter_le _ _
    rw [pairs,plus,step,ih]
    cases h : a.eval w
    · have eq : hitsIn w (a::xs)=hitsIn w xs := by simp [hitsIn,h]
      rw [eq,List.length_cons,show xs.length+1-hitsIn w xs=xs.length-hitsIn w xs+1 by omega,
        more,Nat.pow_add]
      simp only [Bool.false_eq_true,ite_false]
      split <;> simp
    · have eq : hitsIn w (a::xs)=hitsIn w xs+1 := by simp [hitsIn,h]
      rw [eq,List.length_cons]
      by_cases zero : hitsIn w xs=0
      · simp [zero]
      · simp [zero,show ¬hitsIn w xs+1≤1 by omega]

/-- A positive row and all pairwise exclusions on its signed positions. -/
theorem one_block (w : Fin n → Bool) (xs : Row n) :
    mass w (block xs) = if hitsIn w xs=1 then 2^triangle (xs.length-1) else 0 := by
  have first : mass w (block xs)=hitsIn w xs * mass w (pairs xs) := by simp [block,mass]
  rw [first,pair_mass]
  by_cases one : hitsIn w xs=1
  · simp [one]
  · by_cases zero : hitsIn w xs=0
    · simp [zero]
    · simp [one,show ¬hitsIn w xs≤1 by omega]

/-- No disjoint-support hypothesis. Only the clause occurrences are partitioned. -/
def exponent (xs : List (Row n)) :=
  (xs.map (fun x => triangle (x.length-1))).sum

theorem packed_mass (w : Fin n → Bool) (xs : List (Row n))
    (ok : 0 < mass w (xs.flatMap block)) :
    mass w (xs.flatMap block)=2^exponent xs := by
  induction xs with
  | nil => simp [mass,exponent]
  | cons x xs ih =>
    rw [List.flatMap_cons,plus,one_block] at ok ⊢
    have right := Nat.pos_of_mul_pos_left ok
    split at ok
    · rename_i h
      rw [ite_eq_left h,ih right]
      simp only [exponent,List.map_cons,List.sum_cons,Nat.pow_add]
    · simp at ok

theorem permuted {a b : List Nat} (p : a.Perm b) : a.prod=b.prod := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.prod_cons,ih]
  | swap x y rest => simp only [List.prod_cons,Nat.mul_left_comm]
  | trans _ _ h g => exact h.trans g

theorem constant (f : CNF) (xs : List (Row f.n)) (pack : f.clauses.Perm (xs.flatMap block))
    (w : Model f) : weight f w.val=2^exponent xs := by
  have eq := (source_mass f w.val).trans (permuted (pack.map (hitsIn w.val)))
  have pos := positive f w
  rw [eq] at pos
  exact eq.trans (packed_mass w.val xs pos)

def counted (d : Bool) (f : CNF) (xs : List (Row f.n))
    (pack : f.clauses.Perm (xs.flatMap block)) :
    WitnessEquiv (OptionalCount.Target d f) (Model f × Fin (2^exponent xs)) :=
  OptionalCount.uniform d f _ (constant f xs pack)

end NPFormal.OptionalBlocks
