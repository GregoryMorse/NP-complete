import AliasCompiler
import AliasMinimum

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeAliases
open TripleBridge PositiveNaeAnchor PositiveNaeRows PositiveNaeDense PositiveNaeWitnesses
open ExactOnePositiveWires (Slots)

def ordinary {n : Nat} : Shape n → Bool
  | .binary a b => !anchored a && !anchored b
  | _ => false

def extra (p : Input) := ((clean p).tape.filter (fun t => ordinary (shape t))).length

def cost (p : Input) : Nat × Nat :=
  if bad p then (5,10) else if useFrame p then
    (p.n+(labels p).length+4,9+2*(labels p).length+(clean p).tape.length+extra p)
  else (p.n,(clean p).tape.length)

theorem body_size {n r : Nat} (s : Slots n r) (t : Shape n) (ok : t.isUnit = false) :
    (body s t).length = 1 + (if ordinary t then 1 else 0) := by
  cases t with
  | unit => contradiction
  | wide => rfl
  | binary a b =>
    cases ha : anchored a <;> cases hb : anchored b <;> simp [ha,hb,ordinary,body]

private theorem body_length {n r : Nat} (slots : Slots n r) (rows : List (Triple n))
    (valid : ∀ t ∈ rows, (shape t).isUnit = false) :
    (rows.flatMap (fun t => body slots (shape t))).length =
    rows.length + (rows.filter (fun t => ordinary (shape t))).length := by
  induction rows with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih (fun q mem => valid q (List.mem_cons_of_mem _ mem))
    simp only [List.flatMap_cons,List.length_append,tail,List.length_cons,
      body_size slots (shape t) (valid t (by simp)),List.filter_cons]
    split <;> simp_all <;> omega

theorem compiled_size (p : Input) (valid : bad p = false) (hp : 0 < p.n) :
    ((compiled p hp).n,(compiled p hp).tape.length) =
      (p.n+(labels p).length+4, 9+2*(labels p).length+(clean p).tape.length+extra p) := by
  have binding {n r : Nat} (slots : Slots n r) (js : List (Fin r)) :
      (js.flatMap (fun j => rel (n:=n) (r:=r) (original (slots.owner j)) (complement j))).length =
      2*js.length := by
    induction js with
    | nil => rfl
    | cons h t ih =>
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 2 + 2*t.length = 2*(t.length+1)
      omega
  have bankSize : (bank (index p)).length = 2*(labels p).length := by
    unfold bank
    rw [binding,List.length_finRange]
  have rowsSize := body_length (index p) (clean p).tape (fun t mem => no_unit p t mem valid)
  change (p.n+(labels p).length+4,(tape _ hp (clean p).tape).length) = _
  simp only [tape,List.length_map,List.length_append,bankSize,rowsSize]
  have mf : (frame (r:=(labels p).length) hp).length = 9 := rfl
  rw [mf]
  exact congrArg (Prod.mk (p.n+(labels p).length+4))
    (Nat.add_assoc (9+2*(labels p).length) (clean p).tape.length (extra p)).symm


theorem dimensions (b : Bool) (p : Input) :
    ((compile b p).val.n,(compile b p).val.tape.length) = cost p := by
  by_cases h : bad p = false ∧ useFrame p = true
  · rw [show compile b p = _ from dite_eq_left h]
    simpa [cost,h.1,h.2] using compiled_size p h.1 (frame_nonempty _ h.2)
  · rw [show compile b p = _ from dite_eq_right h,target_size]
    cases f : bad p <;> cases g : useFrame p <;> simp_all [cost]

theorem reduction_size (b : Bool) (s : (sourceProblem (signedKind b)).Instance) :
    let q := ((reduction b).map s).val
    (q.n,q.tape.length) = cost (oriented s.val) := dimensions b _

/-- Each indexed test is independent. A free binary has two forbidden diagonal
    assignments and an accepted off-diagonal assignment with the same background. -/
def Test {m n : Nat} (t : Shape m) (rows : List (Edge n)) : Prop :=
  (∀ e ∈ rows, Simple e) ∧ (∃ w, rows.all (eval w) = false) ∧
  (ordinary t = true → ∃ p : Endpoints n, rows.all (eval p.legal) = true ∧
    rows.all (eval p.low) = false ∧ rows.all (eval p.high) = false)

theorem tests_lower {m n : Nat} (ts : List (Triple m)) (blocks : Triple m → List (Edge n))
    (ok : ∀ t ∈ ts, Test (shape t) (blocks t)) :
    ts.length + (ts.filter (fun t => ordinary (shape t))).length ≤ (ts.flatMap blocks).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨simple,⟨w,hw⟩,free⟩ := ok t (by simp)
    have one := one_minimum _ _ hw
    have tail := ih (fun q mem => ok q (List.mem_cons_of_mem _ mem))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.filter_cons]
    split
    · rename_i h
      obtain ⟨p,hp,a,b⟩ := free h
      have := binary_minimum _ simple p hp a b
      simp only [List.length_cons]
      omega
    · omega

/-- Distinct labels reserved for the retained data, mixed polarities, four
    frame signals and any independent tag. -/
theorem capacity {n k : Nat} (place : Fin k → Fin n) (inj : Function.Injective place) :
    k ≤ n := by
  have unique : ((List.finRange k).map place).Nodup :=
    (List.nodup_finRange k).map place (fun _ _ h e => h (inj e))
  have sub : (List.finRange k).map place ⊆ List.finRange n := fun i _ => List.mem_finRange i
  simpa using unique.length_le_of_subset sub

/-- Two distinct encodings of one legal input agree on every prescribed signal.
    The extra bit for strict division can occur anywhere. -/
theorem strict_capacity {n k : Nat} (place : Fin k → Fin n) (inj : Function.Injective place)
    (u v : Fin n → Bool) (different : u ≠ v) (fixed : ∀ i, u (place i) = v (place i)) :
    k+1 ≤ n := by
  obtain ⟨j,h⟩ : ∃ j, u j ≠ v j := by
    apply Classical.byContradiction
    intro no
    exact different (funext fun j => Classical.byContradiction fun ne => no ⟨j,ne⟩)
  have unique : ((List.finRange k).map place).Nodup :=
    (List.nodup_finRange k).map place (fun _ _ h e => h (inj e))
  have outside : j ∉ (List.finRange k).map place := by
    intro inside
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inside
    exact h (fixed i)
  have sub : j :: (List.finRange k).map place ⊆ List.finRange n := fun i _ => List.mem_finRange i
  simpa using (List.nodup_cons.mpr ⟨outside,unique⟩).length_le_of_subset sub

theorem frame_optimal (p : Input) (ok : bad p = false) (active : useFrame p = true)
    (n tags : Nat) (place : Fin (p.n+(labels p).length+4+tags) → Fin n)
    (inj : Function.Injective place) (header : List (Edge 5)) (layout : header ⊆ phase)
    (fixed : ∀ w, header.all (eval w) = true → Fixed w)
    (rows : List (Edge n)) (simple : ∀ e ∈ rows, Simple e)
    (w : Fin n → Bool) (sat : rows.all (eval w) = true)
    (port : Fin (2*(labels p).length) → Fin n) (separate : Function.Injective port)
    (mate : Fin (2*(labels p).length) → Fin (2*(labels p).length))
    (context : (Fin n → Bool) → Prop) (base : context w)
    (free : ∀ i, context (PositiveNaeUnique.flip w (port i)))
    (forces : ∀ v, context v → rows.all (eval v) = true → ∀ i, v (port i) ≠ v (port (mate i)))
    (blocks : Triple p.n → List (Edge n))
    (tests : ∀ t ∈ (clean p).tape, Test (shape t) (blocks t)) :
    (cost p).1 + tags ≤ n ∧
    (cost p).2 ≤ header.length + rows.length + ((clean p).tape.flatMap blocks).length := by
  have headerBound := phase_minimum header layout fixed
  have bankBound := bank_minimum rows simple w sat port separate mate context base free forces
  have bodyBound := tests_lower _ _ tests
  simp only [cost,ok,active,extra,Bool.false_eq_true,ite_true,ite_false]
  exact ⟨capacity place inj,by
    rw [Nat.add_assoc (9 + 2 * (labels p).length)]
    exact Nat.add_le_add (Nat.add_le_add headerBound bankBound) bodyBound⟩

theorem copy_optimal (p : Input) (ok : bad p = false) (inactive : useFrame p = false)
    (n tags : Nat) (place : Fin (p.n+tags) → Fin n) (inj : Function.Injective place)
    (blocks : Triple p.n → List (Edge n))
    (tests : ∀ t ∈ (clean p).tape, Test (shape t) (blocks t)) :
    (cost p).1 + tags ≤ n ∧ (cost p).2 ≤ ((clean p).tape.flatMap blocks).length := by
  simp only [cost,ok,inactive,Bool.false_eq_true,ite_false]
  exact ⟨capacity place inj,Nat.le_trans (Nat.le_add_right _ _) (tests_lower _ _ tests)⟩

end NPFormal.NaeAliases
