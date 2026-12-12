import LastPermutation
import SeamRotation
import UndirectedPathEndpoints

namespace NPFormal.OneLeafCyclePath

open PermutationMatrix HamiltonianMatrix
open SeamRotation (AcrossSeam EndLabels RotatedCycles)

abbrev IsSeam {n : Nat} (short : 2 ≤ n) (u v : Fin n) :=
  (u = zero n short ∧ v = first n short) ∨ (u = first n short ∧ v = zero n short)

def cut {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool) (u v : Fin n) : Bool :=
  if IsSeam short u v then false else base u v

def adjacent {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool) :
    Fin (n+1) → Fin (n+1) → Bool :=
  Fin.lastCases (Fin.lastCases false (fun v => v == zero n short))
    (fun u => Fin.lastCases (u == zero n short) (cut short base u))

theorem old_arc {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool) (u v : Fin n) :
    adjacent short base u.castSucc v.castSucc = cut short base u v := by
  simp [adjacent]

theorem leaf_arc {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool) (u : Fin n) :
    adjacent short base u.castSucc (Fin.last n) = (u == zero n short) := by
  simp [adjacent]

private theorem seam_comm {n : Nat} (short : 2 ≤ n) (u v : Fin n) :
    IsSeam short u v ↔ IsSeam short v u := by
  constructor <;> rintro (⟨left,right⟩ | ⟨left,right⟩)
  all_goals first | exact Or.inr ⟨right,left⟩ | exact Or.inl ⟨right,left⟩

theorem symmetric {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool)
    (sym : ∀ u v, base u v = base v u) (u v : Fin (n+1)) :
    adjacent short base u v = adjacent short base v u := by
  refine Fin.lastCases ?_ (fun a => ?_) u <;> refine Fin.lastCases ?_ (fun b => ?_) v
  · rfl
  · simp [adjacent]
  · simp [adjacent]
  · simp only [old_arc,cut]
    by_cases atSeam : IsSeam short a b
    · simp only [ite_eq_left atSeam, ite_eq_left ((seam_comm short a b).mp atSeam)]
    · have off : ¬IsSeam short b a := fun yes => atSeam ((seam_comm short a b).mpr yes)
      simp only [ite_eq_right atSeam, ite_eq_right off, sym]

private theorem leaf_only {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool) (v : Fin (n+1))
    (edge : adjacent short base (Fin.last n) v = true) : v = (zero n short).castSucc := by
  revert edge
  refine Fin.lastCases ?_ (fun u => ?_) v
  · intro bad
    simp [adjacent] at bad
  · intro edge
    simp only [adjacent, Fin.lastCases_last, Fin.lastCases_castSucc] at edge
    exact congrArg Fin.castSucc (eq_of_beq edge)

private theorem first_only {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool) (neighbor : Fin n)
    (others : ∀ v, base (first n short) v = true → v = zero n short ∨ v = neighbor)
    (v : Fin (n+1)) (edge : adjacent short base (first n short).castSucc v = true) :
    v = neighbor.castSucc := by
  revert edge
  refine Fin.lastCases ?_ (fun u => ?_) v
  · intro edge
    rw [leaf_arc] at edge
    have same := congrArg (fun x : Fin n => x.val) (eq_of_beq edge)
    change 1 = 0 at same
    omega
  · intro edge
    rw [old_arc,cut] at edge
    by_cases blocked : IsSeam short (first n short) u
    · simp [blocked] at edge
    · rw [ite_eq_right blocked] at edge
      rcases others u edge with root | only
      · exact (blocked (Or.inr ⟨rfl,root⟩)).elim
      · exact congrArg Fin.castSucc only

private theorem avoids_seam {n : Nat} (large : 3 ≤ n) (p : Permutation n)
    (ends : EndLabels (by omega : 2 ≤ n) p) (u v : Fin n) (successor : v.val = u.val+1) :
    ¬IsSeam (by omega : 2 ≤ n) (p.val u) (p.val v) := by
  rintro (⟨left,_⟩ | ⟨left,right⟩)
  · have final := congrArg Fin.val (p.property.1 _ _ (left.trans ends.2.symm))
    change u.val=n-1 at final
    have bound := v.isLt
    omega
  · have initial := congrArg Fin.val (p.property.1 _ _ (left.trans ends.1.symm))
    have final := congrArg Fin.val (p.property.1 _ _ (right.trans ends.2.symm))
    change u.val=0 at initial
    change v.val=n-1 at final
    omega

private theorem step_at {n : Nat} (large : 3 ≤ n) (base : Fin n → Fin n → Bool)
    (bridge : base (zero n (by omega)) (first n (by omega)) = true)
    (p : Permutation n) (ends : EndLabels (by omega : 2 ≤ n) p) (i : Fin n) :
    adjacent (by omega) base (((LastPermutation.witnesses n).encode p).val.val i.castSucc)
      (((LastPermutation.witnesses n).encode p).val.val i.succ) =
      base (p.val i) (p.val (next i)) := by
  by_cases before : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,before⟩
    have position : i.succ = j.castSucc := Fin.ext rfl
    have advance : next i = j := Fin.ext (Nat.mod_eq_of_lt before)
    rw [position, LastPermutation.encode_cast, LastPermutation.encode_cast,
      old_arc, cut, ite_eq_right (avoids_seam large p ends i j rfl), advance]
  · have final : i.val+1 = n := by have bound := i.isLt; omega
    have position : i.succ = Fin.last n := Fin.ext final
    have wrap : next i = zero n (by omega) := by
      apply Fin.ext
      change (i.val+1)%n = 0
      rw [final, Nat.mod_self]
    have lastBefore : i = last n (by omega) := Fin.ext (by change i.val=n-1; omega)
    have root : p.val i = zero n (by omega) := (congrArg p.val lastBefore).trans ends.2
    rw [position, ((LastPermutation.witnesses n).encode p).property,
      LastPermutation.encode_cast, leaf_arc, wrap, root, ends.1, bridge]
    simp

theorem steps_iff {n : Nat} (large : 3 ≤ n) (base : Fin n → Fin n → Bool)
    (bridge : base (zero n (by omega)) (first n (by omega)) = true)
    (p : Permutation n) (ends : EndLabels (by omega : 2 ≤ n) p) :
    PathCycleSemantics.steps (adjacent (by omega) base) ((LastPermutation.witnesses n).encode p).val ↔
      Traversal base p.val := by
  constructor
  · intro walk i
    exact (step_at large base bridge p ends i).symm.trans (walk i.castSucc i.succ rfl)
  · intro cycle u v successor
    let i : Fin n := ⟨u.val, by have bound := v.isLt; omega⟩
    have left : i.castSucc = u := Fin.ext rfl
    have right : i.succ = v := Fin.ext successor.symm
    rw [← left, ← right, step_at large base bridge p ends]
    exact cycle i

abbrev PathWitness {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool) :=
  {p : Permutation (n+1) // PathCycleSemantics.steps (adjacent short base) p ∧
    PathCycleSemantics.direction false p}

theorem endpoints {n : Nat} (large : 3 ≤ n) (base : Fin n → Fin n → Bool)
    (sym : ∀ u v, base u v = base v u) (neighbor : Fin n)
    (others : ∀ v, base (first n (by omega)) v = true → v = zero n (by omega) ∨ v = neighbor)
    (p : PathWitness (by omega) base) :
    p.val.val (zero n (by omega)).castSucc = (first n (by omega)).castSucc ∧
      p.val.val (Fin.last n) = Fin.last n := by
  exact UndirectedPathEndpoints.ordered_endpoints (by omega : 2 ≤ n+1)
    (adjacent (by omega) base) (symmetric (by omega) base sym)
    p.val p.property.1 p.property.2 (first n (by omega)).castSucc (Fin.last n) neighbor.castSucc
    (zero n (by omega)).castSucc (by change 1 < n; omega) (first_only (by omega) base neighbor others)
    (leaf_only (by omega) base)

private def lastOf {n : Nat} (large : 3 ≤ n) (base : Fin n → Fin n → Bool)
    (sym : ∀ u v, base u v = base v u) (neighbor : Fin n)
    (others : ∀ v, base (first n (by omega)) v = true → v = zero n (by omega) ∨ v = neighbor)
    (p : PathWitness (by omega) base) : LastPermutation.FixedLast n :=
  ⟨p.val,(endpoints large base sym neighbor others p).2⟩

private def reclose {n : Nat} (large : 3 ≤ n) (base : Fin n → Fin n → Bool)
    (sym : ∀ u v, base u v = base v u) (neighbor : Fin n)
    (others : ∀ v, base (first n (by omega)) v = true → v = zero n (by omega) ∨ v = neighbor)
    (bridge : base (zero n (by omega)) (first n (by omega)) = true)
    (p : PathWitness (by omega) base) : RotatedCycles (by omega) base := by
  have short : 2 ≤ n := by omega
  let lifted := lastOf large base sym neighbor others p
  let cycle := (LastPermutation.witnesses n).decode lifted
  have endLabels : EndLabels short cycle := by
    constructor
    · have actual := LastPermutation.decode_cast lifted (zero n short)
      have start := (endpoints large base sym neighbor others p).1
      exact Fin.ext (congrArg (fun u : Fin (n+1) => u.val) (actual.trans start))
    · have link := p.property.1 (last n short).castSucc (Fin.last n)
        (by change n=n-1+1; omega)
      have tail := LastPermutation.decode_cast lifted (last n short)
      change (cycle.val (last n short)).castSucc = p.val.val (last n short).castSucc at tail
      rw [← tail, (endpoints large base sym neighbor others p).2, leaf_arc] at link
      exact eq_of_beq link
  refine ⟨cycle,endLabels,(steps_iff large base bridge cycle endLabels).mp ?_⟩
  rw [(LastPermutation.witnesses n).encode_decode lifted]
  exact p.property.1

def rotatedWitnesses {n : Nat} (large : 3 ≤ n) (base : Fin n → Fin n → Bool)
    (sym : ∀ u v, base u v = base v u) (neighbor : Fin n)
    (others : ∀ v, base (first n (by omega)) v = true → v = zero n (by omega) ∨ v = neighbor)
    (bridge : base (zero n (by omega)) (first n (by omega)) = true) :
    WitnessEquiv (RotatedCycles (by omega) base) (PathWitness (by omega) base) where
  encode p := ⟨((LastPermutation.witnesses n).encode p.val).val,
    (steps_iff large base bridge p.val p.property.1).mpr p.property.2, by
      intro _ i j firstPos lastPos _
      have left : i = (zero n (by omega)).castSucc := Fin.ext firstPos
      have right : j = Fin.last n := Fin.ext (by change j.val=n; omega)
      have result :
          (((LastPermutation.witnesses n).encode p.val).val.val
            (zero n (by omega)).castSucc).val <
          (((LastPermutation.witnesses n).encode p.val).val.val (Fin.last n)).val := by
        rw [LastPermutation.encode_cast, p.property.1.1,
        ((LastPermutation.witnesses n).encode p.val).property]
        change 1 < n
        omega
      simpa only [left,right] using result⟩
  decode := reclose large base sym neighbor others bridge
  decode_encode p := Subtype.ext ((LastPermutation.witnesses n).decode_encode p.val)
  encode_decode p := Subtype.ext
    (congrArg (fun w : LastPermutation.FixedLast n => w.val)
      ((LastPermutation.witnesses n).encode_decode (lastOf large base sym neighbor others p)))

def witnesses {n : Nat} (large : 3 ≤ n) (base : Fin n → Fin n → Bool)
    (sym : ∀ u v, base u v = base v u) (neighbor : Fin n)
    (others : ∀ v, base (first n (by omega)) v = true → v = zero n (by omega) ∨ v = neighbor)
    (bridge : base (zero n (by omega)) (first n (by omega)) = true) :
    WitnessEquiv (AcrossSeam (by omega) base) (PathWitness (by omega) base) :=
  (SeamRotation.witnesses (by omega) base).trans (rotatedWitnesses large base sym neighbor others bridge)

end NPFormal.OneLeafCyclePath
