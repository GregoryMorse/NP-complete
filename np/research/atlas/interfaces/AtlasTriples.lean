import TripleBridge
import AtlasBasis
import AtlasPairs
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasTriples
open TripleBridge AtlasBasis LocalTupleClauses

variable {n : Nat}
def flip (t : Triple n) : Triple n := ⟨negate t.first,negate t.second,negate t.third⟩

theorem twice (t : Triple n) : flip (flip t) = t := by simp [flip,negate]

def same (one : Bool) (a b : Triple n) : Bool :=
  decide (a.literals.Perm b.literals ∨ one = false ∧ a.literals.Perm (flip b).literals)

theorem swap {a b : Triple n} (p : a.literals.Perm (flip b).literals) :
    (flip a).literals.Perm b.literals := by
  rw [← twice b]
  exact p.map negate

theorem symmetric (one : Bool) {a b : Triple n} (h : same one a b = true) : same one b a = true := by
  unfold same at *
  apply decide_eq_true
  rcases of_decide_eq_true h with p | ⟨f,p⟩
  · exact Or.inl p.symm
  · exact Or.inr ⟨f,(swap p).symm⟩

theorem laws (one : Bool) : OrderLaws (@same n one) where
  refl t := decide_eq_true (Or.inl (List.Perm.refl _))
  trans {a b c} ab bc := by
    unfold same at *
    apply decide_eq_true
    rcases of_decide_eq_true ab with x | ⟨f,x⟩ <;> rcases of_decide_eq_true bc with y | ⟨g,y⟩
    · exact Or.inl (x.trans y)
    · exact Or.inr ⟨g,x.trans y⟩
    · exact Or.inr ⟨f,x.trans (y.map negate)⟩
    · exact Or.inl (x.trans (swap y))

theorem permuted (one : Bool) (w : Fin n → Bool) {a b : Triple n}
    (p : a.literals.Perm b.literals) : TripleBridge.holds one w a = TripleBridge.holds one w b := by
  have sums : ∀ {xs ys : List Nat}, xs.Perm ys → xs.sum = ys.sum := by
    intro xs ys h
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ left right => exact left.trans right
  have eq := sums (p.map (fun x => FiniteRegions.indicator (x.eval w)))
  simp only [Triple.literals,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,← Nat.add_assoc] at eq
  unfold TripleBridge.holds TripleBridge.truth
  rw [eq]

theorem semantics (one : Bool) (w : Fin n → Bool) {a b : Triple n}
    (h : same one a b = true) : TripleBridge.holds one w a = TripleBridge.holds one w b := by
  unfold same at h
  rcases of_decide_eq_true h with p | ⟨rfl,p⟩
  · exact permuted _ _ p
  rw [permuted _ _ p]
  cases x : b.first.eval w <;> cases y : b.second.eval w <;> cases z : b.third.eval w <;>
    simp [TripleBridge.holds,TripleBridge.truth,flip,x,y,z,FiniteRegions.indicator]

def ordered (t : Triple n) : Triple n :=
  match t.literals.mergeSort (fun x y => decide (signedCode x ≤ signedCode y)) with
  | [x,y,z] => ⟨x,y,z⟩
  | _ => t

theorem ordering (t : Triple n) : (ordered t).literals.Perm t.literals := by
  have p := List.mergeSort_perm t.literals (fun x y => decide (signedCode x ≤ signedCode y))
  unfold ordered
  split
  next x y z eq => rw [eq] at p; exact p
  next => exact List.Perm.refl _

/-- B05 has positive input literals. The negative representative is
    lexicographically first for NAE. Multiplicities inside a row survive. -/
def representative (one : Bool) (t : Triple n) := ordered (if one then t else flip t)

theorem represents (one : Bool) (t : Triple n) : same one (representative one t) t = true := by
  apply decide_eq_true
  cases one with
  | true => exact Or.inl (ordering _)
  | false => exact Or.inr ⟨rfl,ordering _⟩

def rows (one : Bool) (xs : List (Triple n)) : List (Triple n) :=
  ((basis (same one) xs).map (representative one)).mergeSort
    (fun a b => decide (a.literals.map signedCode ≤ b.literals.map signedCode))

theorem records (one : Bool) (xs : List (Triple n)) :
    (rows one xs).Perm ((basis (same one) xs).map (representative one)) :=
  List.mergeSort_perm _ _

theorem attains (one : Bool) (xs : List (Triple n)) :
    Justifies (same one) (rows one xs) xs ∧ Justifies (same one) xs (rows one xs) := by
  obtain ⟨kept,covered,_⟩ := computed (laws one) xs
  constructor
  · intro t h
    obtain ⟨a,ha,at'⟩ := covered t h
    exact ⟨_,(records one xs).mem_iff.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),
      (laws one).trans (represents one a) at'⟩
  · intro t h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((records one xs).mem_iff.mp h)
    exact ⟨a,kept ha,symmetric one (represents one a)⟩

theorem minimum (one : Bool) (xs other : List (Triple n))
    (ok : Justifies (same one) other xs) : (rows one xs).length ≤ other.length := by
  obtain ⟨kept,_,apart⟩ := computed (laws one) xs
  have price (l : List (Triple n)) : (l.map (fun _ => 1 : Triple n → Nat)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_comm]
  rw [(records one xs).length_eq,List.length_map,← price,← price other]
  apply match_cost (laws one) _ _ _ apart
  intro t ht
  obtain ⟨a,ha,at'⟩ := ok _ (kept ht)
  exact ⟨a,ha,symmetric one at',at',Nat.le_refl _⟩

theorem all_rows (one : Bool) (xs : List (Triple n)) (w : Fin n → Bool) :
    (rows one xs).all (TripleBridge.holds one w) = true ↔ xs.all (TripleBridge.holds one w) = true := by
  have step {l r : List (Triple n)} (ok : Justifies (same one) l r)
      (good : l.all (TripleBridge.holds one w) = true) : r.all (TripleBridge.holds one w) = true := by
    apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨a,ha,e⟩ := ok t ht
    exact (semantics one w e).symm.trans (List.all_eq_true.mp good a ha)
  exact ⟨step (attains one xs).1,step (attains one xs).2⟩

def src (one : Bool) := if one then Kind.positiveExactOne else Kind.positiveNae
def dst (one : Bool) := if one then Kind.exactOne else Kind.nae

def convert (one : Bool) (p : Input) : Input := ⟨p.n,rows one p.tape⟩

theorem valid (one : Bool) (p : Input) (w : Fin p.n → Bool) :
    accepts (dst one) (convert one p) w = true ↔ accepts (src one) p w = true := by
  cases one <;> simp only [accepts,dst,src,convert,Kind.exact,Kind.normalized,
    Bool.false_eq_true,ite_false,ite_true,Bool.and_eq_true,all_rows]

def route (one : Bool) : ParsimoniousReduction (sourceProblem (src one)) (sourceProblem (dst one)) where
  map p := ⟨convert one p.val, by cases one <;> rfl⟩
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (fun w => (valid one p.val w).symm)

end NPFormal.AtlasTriples
