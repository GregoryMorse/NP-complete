import TerminalCutoff
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace TernaryColor

def flipColors (bad : Row) : Bool :=
  (bad.1 && bad.2.1) || (bad.1 && bad.2.2) || (bad.2.1 && bad.2.2)

def turned (b r : Row) := if flipColors b then opposite r else r

def orient (b r : Row) : Row :=
  let t := turned b r
  if (turned b b).1 then (t.2.2,t.2.1,t.1)
  else if (turned b b).2.1 then (t.1,t.2.2,t.2.1) else t

def Canonical (b : Row) := b=(false,false,false) ∨ b=(false,false,true)

theorem canonical (b : Row) : Canonical (orient b b) := by
  rcases b with ⟨x,y,z⟩
  unfold Canonical
  revert x y z
  decide

theorem back (b r : Row) : orient b (orient b r) = r := by
  rcases b with ⟨a,c,d⟩
  rcases r with ⟨x,y,z⟩
  revert a c d x y z
  decide

def paint (b : Row) (c : Color) := if flipColors b then invert c else c

def move (b : Row) : Nat → Nat
  | 0 => if flipColors b then 1 else 0
  | 1 => if flipColors b then 0 else 1
  | 2 => 2
  | 3 => if (turned b b).1 then 5 else 3
  | 4 => if !(turned b b).1 && (turned b b).2.1 then 5 else 4
  | 5 => if (turned b b).1 then 3 else if (turned b b).2.1 then 4 else 5
  | i => i

theorem move_laws (b : Row) (i : Nat) (lt : i < 6) :
    move b i < 6 ∧ move b (move b i) = i ∧
    ∀ x y z : Bool, base (orient b (x,y,z)) (move b i) = paint b (base (x,y,z) i) := by
  rcases b with ⟨p,q,r⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> clear lt <;> revert p q r <;> decide +kernel

abbrev slots (n : Nat) := List.range' 6 n

def name (vs : List Nat) (b : Row) (i : Nat) :=
  if i < 6 then move b i else 6 + vs.idxOf i

abbrev live (vs : List Nat) (i : Nat) := i < 6 ∨ i ∈ vs

theorem injection {vs : List Nat} (b : Row) {i j : Nat} (hi : live vs i) (hj : live vs j) :
    name vs b i = name vs b j ↔ i = j := by
  refine ⟨fun eq => ?_,by rintro rfl; rfl⟩
  unfold name at eq
  split at eq <;> rename_i a <;> split at eq <;> rename_i d
  · have u := congrArg (move b) eq
    simpa [(move_laws b i a).2.1,(move_laws b j d).2.1] using u
  · have := (move_laws b i a).1; omega
  · have := (move_laws b j d).1; omega
  · have mi := List.idxOf_lt_length_iff.mpr (hi.resolve_left a)
    have mj := List.idxOf_lt_length_iff.mpr (hj.resolve_left d)
    have same := Nat.add_left_cancel eq
    exact (List.getElem_idxOf mi).symm.trans
      ((congrArg (fun t : Fin vs.length => vs[t.val]) (show (⟨_,mi⟩ : Fin vs.length) = ⟨_,mj⟩ from Fin.ext same)).trans (List.getElem_idxOf mj))

theorem index_at {xs : List Nat} (nd : xs.Nodup) {i : Nat} (hi : i < xs.length) :
    xs.idxOf xs[i] = i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < xs.length := by simpa using hi
      have ne : x ≠ xs[i] := by
        intro eq
        exact (List.nodup_cons.mp nd).1 (eq.symm ▸ List.getElem_mem lt)
      simp [List.idxOf_cons,ne,Ne.symm ne,ih (List.nodup_cons.mp nd).2 lt]

variable {vs : List Nat} {es : Graph}

theorem names (fit : Fits vs es) (b : Row) :
    vs.map (name vs b) = slots vs.length := by
  apply List.ext_getElem (by simp [slots])
  intro i h k
  rw [List.getElem_map,List.getElem_range']
  have hi : i < vs.length := by simpa using h
  have far := fit.2.1 _ (List.getElem_mem hi)
  simp [name,Nat.not_lt_of_ge far,index_at fit.1 hi]

def Related (vs : List Nat) (b : Row) (xs : List Nat) (f g : Word) : Prop :=
  ∀ i, live xs i → g (name vs b i) = paint b (f i)

theorem change_one {b : Row} {f g : Word} {xs : List Nat} (h : Related vs b xs f g)
    {i : Nat} (sub : i::xs ⊆ vs) (c : Color) :
    Related vs b (i::xs) (put f i c) (put g (name vs b i) (paint b c)) := by
  intro j hj
  have full : live vs j := hj.imp_right (fun m => sub m)
  have m : i ∈ vs := sub (by simp)
  simp only [put,injection b full (Or.inr m)]
  by_cases same : j=i
  · simp [same]
  · have old : live xs j := hj.imp_right (fun x => (List.mem_cons.mp x).resolve_left same)
    simp [same,h j old]

def given (i : Nat) (p : Word → Bool) (c : Color) (w : Word) := p (put w i c)

theorem step_count (xs : List Nat) (i : Nat) (w : Word) (p : Word → Bool) :
    (extend (i::xs) w).countP p =
    (extend xs w).countP (given i p 0) + (extend xs w).countP (given i p 1) +
    (extend xs w).countP (given i p 2) := by
  rw [extend]
  generalize extend xs w = ys
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons,List.countP_append,ih]
    simp only [List.countP_cons,List.countP_nil,given,Nat.zero_add]
    ac_rfl

theorem switch_count (b : Row) (xs : List Nat) (sub : xs ⊆ vs) (r : Row)
    (p q : Word → Bool) (law : ∀ f g, Related vs b xs f g → (p f = true ↔ q g = true)) :
    (extend xs (base r)).countP p =
    (extend (xs.map (name vs b)) (base (orient b r))).countP q := by
  induction xs generalizing p q with
  | nil =>
    simp only [extend,List.map_nil,List.countP_cons,List.countP_nil]
    have same : Related vs b [] (base r) (base (orient b r)) := by
      intro i hi
      have a : i < 6 := hi.resolve_right (List.not_mem_nil)
      rcases r with ⟨x,y,z⟩
      simpa [name,a] using (move_laws b i a).2.2 x y z
    simp [law _ _ same]
  | cons i xs ih =>
    have step (c : Color) : (extend xs (base r)).countP (given i p c) =
        (extend (xs.map (name vs b)) (base (orient b r))).countP
        (given (name vs b i) q (paint b c)) :=
      ih (fun _ m => sub (List.mem_cons_of_mem _ m)) _ _
        (fun _ _ h => law _ _ (change_one h sub c))
    rw [List.map_cons,step_count,step_count,step,step,step]
    cases eq : flipColors b
    · simp [paint,eq]
    · have a : paint b 0 = 1 := by rw [paint,ite_eq_left eq]; rfl
      have c : paint b 1 = 0 := by rw [paint,ite_eq_left eq]; rfl
      have d : paint b 2 = 2 := by rw [paint,ite_eq_left eq]; rfl
      rw [a,c,d,Nat.add_comm _ ((extend _ _).countP (given _ _ 0))]

end TernaryColor
