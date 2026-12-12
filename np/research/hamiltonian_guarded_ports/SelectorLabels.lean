import Std

namespace NPFormal.SelectorLabels

inductive Vertex (p k : Nat) where
  | connector : Fin (p+1) → Vertex p k
  | row : Fin p → Fin 8 → Vertex p k
  | port : Fin p → Bool → Vertex p k
  | exterior : Fin k → Vertex p k
  deriving DecidableEq, Repr

/-- Labels used by the guarded selector, with k vertices outside the gadget.
    Port false is the entry and port true is the exit. -/
def label {p k : Nat} : Vertex p k → Fin (11*p+1+k)
  | .connector i => ⟨if i.val = 0 then 0 else 10*p+i.val, by
      have := i.isLt
      split <;> omega⟩
  | .row i j => ⟨1 + 8*i.val + j.val, by
      have := i.isLt
      have := j.isLt
      omega⟩
  | .port i leave => ⟨1 + 8*p + 2*i.val + (if leave then 1 else 0), by
      have := i.isLt
      split <;> omega⟩
  | .exterior v => ⟨11*p+1+v.val, by have := v.isLt; omega⟩

/-- Read the role and its local coordinates directly from one output label. -/
def vertexAt {p k : Nat} (x : Fin (11*p+1+k)) : Vertex p k :=
  if _atRoot : x.val = 0 then .connector ⟨0, by omega⟩
  else if _inRow : x.val ≤ 8*p then .row ⟨(x.val-1)/8, by omega⟩ ⟨(x.val-1)%8, by omega⟩
  else if _inPort : x.val ≤ 10*p then
    .port ⟨(x.val-(1+8*p))/2, by omega⟩ (decide ((x.val-(1+8*p))%2 = 1))
  else if _inConnector : x.val ≤ 11*p then .connector ⟨x.val-10*p, by omega⟩
  else .exterior ⟨x.val-(11*p+1), by have := x.isLt; omega⟩

theorem label_vertexAt {p k : Nat} (x : Fin (11*p+1+k)) : label (vertexAt x) = x := by
  apply Fin.ext
  unfold vertexAt
  split
  · rename_i atZero
    simpa [label] using atZero.symm
  split
  · change 1 + 8*((x.val-1)/8) + (x.val-1)%8 = x.val
    omega
  split
  · change 1 + 8*p + 2*((x.val-(1+8*p))/2)
      + (if decide ((x.val-(1+8*p))%2 = 1) then 1 else 0) = x.val
    by_cases odd : (x.val-(1+8*p))%2 = 1 <;> simp [odd] <;> omega
  split
  · have nonZero : x.val-10*p ≠ 0 := by omega
    simp [label, nonZero]
    omega
  · simp only [label]
    omega

theorem vertexAt_label {p k : Nat} (v : Vertex p k) : vertexAt (label v) = v := by
  cases v with
  | connector i =>
    have bound := i.isLt
    by_cases atZero : i.val = 0
    · have h : i = (0 : Fin (p+1)) := Fin.ext atZero
      subst i
      simp [label, vertexAt]
    · have z : 10*p+i.val ≠ 0 := by omega
      have r : ¬ 10*p+i.val ≤ 8*p := by omega
      have q : ¬ 10*p+i.val ≤ 10*p := by omega
      have h : 10*p+i.val ≤ 11*p := by omega
      simp [label, atZero, vertexAt, r, q, h]
  | row i j =>
    have ib := i.isLt
    have jb := j.isLt
    have r : 1+8*i.val+j.val ≤ 8*p := by omega
    have rowIndex : (⟨(1+8*i.val+j.val-1)/8, by omega⟩ : Fin p) = i := Fin.ext (by change (1+8*i.val+j.val-1)/8 = i.val; omega)
    have rowSlot : (⟨(1+8*i.val+j.val-1)%8, by omega⟩ : Fin 8) = j := Fin.ext (by change (1+8*i.val+j.val-1)%8 = j.val; omega)
    simp [label, vertexAt, r, rowIndex, rowSlot]
  | port i leave =>
    have ib := i.isLt
    let x := 1+8*p+2*i.val+(if leave then 1 else 0)
    have z : x ≠ 0 := by dsimp [x]; split <;> omega
    have r : ¬ x ≤ 8*p := by dsimp [x]; split <;> omega
    have q : x ≤ 10*p := by dsimp [x]; split <;> omega
    have portIndex : (⟨(x-(1+8*p))/2, by dsimp [x]; split <;> omega⟩ : Fin p) = i :=
      Fin.ext (by dsimp [x]; split <;> omega)
    have flag : decide ((x-(1+8*p))%2 = 1) = leave := by
      cases leave <;> simp only [x, Bool.false_eq_true, ite_false, ite_true] <;>
        first | exact decide_eq_false (by omega) | exact decide_eq_true (by omega)
    change vertexAt (⟨x, by dsimp [x]; split <;> omega⟩ : Fin (11*p+1+k)) = .port i leave
    simp [vertexAt, z, r, q, portIndex, flag]
  | exterior u =>
    have ub := u.isLt
    have r : ¬ 11*p+1+u.val ≤ 8*p := by omega
    have q : ¬ 11*p+1+u.val ≤ 10*p := by omega
    have terminal : ¬ 11*p+1+u.val ≤ 11*p := by omega
    simp [label, vertexAt, r, q, terminal]

theorem label_injective {p k : Nat} : Function.Injective (@label p k) := by
  intro u v same
  simpa only [vertexAt_label] using congrArg (@vertexAt p k) same

theorem label_surjective {p k : Nat} : Function.Surjective (@label p k) :=
  fun i => ⟨vertexAt i, label_vertexAt i⟩

end NPFormal.SelectorLabels
