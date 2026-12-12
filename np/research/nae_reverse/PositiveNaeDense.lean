import PositiveNaeRows
import ExactOnePositiveIndex

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PositiveNaeDense
open TripleBridge PositiveNaeAnchor PositiveNaeRows
open ExactOnePositiveWires (Slots)

def original {n r : Nat} (i : Fin n) : Fin (n+r+4) := ⟨i.val,by have := i.isLt; omega⟩

def complement {n r : Nat} (j : Fin r) : Fin (n+r+4) := ⟨n+j.val,by have := j.isLt; omega⟩

def reference {n r : Nat} (j : Fin 4) : Fin (n+r+4) := ⟨n+r+j.val,by have := j.isLt; omega⟩

def phaseIndex {n r : Nat} (hn : 0 < n) (i : Fin 5) : Fin (n+r+4) :=
  if i.val = 0 then original ⟨0,hn⟩ else reference ⟨i.val-1,by have := i.isLt; omega⟩

theorem phase_injective {n r : Nat} (hn : 0 < n) :
    Function.Injective (phaseIndex (r:=r) hn) := by
  intro i j eq
  apply Fin.ext
  have val := congrArg Fin.val eq
  unfold phaseIndex at val
  split at val <;> split at val <;> simp only [original,reference] at val <;> omega

def dense {n r : Nat} (slots : Slots n r) (l : Literal n) : Fin (n+r+4) :=
  if l.positive then original l.index
  else (slots.find l.index).elim (original l.index) complement

theorem dense_low {n r : Nat} (slots : Slots n r) (l : Literal n) : (dense slots l).val < n+r := by
  have limit := l.index.isLt
  unfold dense
  split
  · simp [original]; omega
  · cases h : slots.find l.index with
    | none => simp [h,original]; omega
    | some j => simp [h,complement]

private def origin {n r : Nat} (slots : Slots n r) (i : Fin (n+r+4)) : Option (Fin n) :=
  if h : i.val < n then some ⟨i.val,h⟩
  else if h' : i.val < n+r then some (slots.owner ⟨i.val-n,by omega⟩) else none

private theorem origin_dense {n r : Nat} (slots : Slots n r) (l : Literal n) :
    origin slots (dense slots l) = some l.index := by
  have keep : origin slots (original l.index) = some l.index := by simp [origin,original,l.index.isLt]
  unfold dense
  split
  · exact keep
  · cases h : slots.find l.index with
    | none => exact keep
    | some j =>
      have lower : ¬ n+j.val < n := by omega
      have upper : n+j.val < n+r := Nat.add_lt_add_left j.isLt n
      simp [origin,complement,lower,upper,h,slots.agreement _ _ h]

theorem dense_distinct {n r : Nat} (slots : Slots n r) (a b : Literal n) (different : a.index ≠ b.index) :
    dense slots a ≠ dense slots b := by
  intro collide
  have same := congrArg (origin slots) collide
  rw [origin_dense,origin_dense] at same
  exact different (Option.some.inj same)

def frame {n r : Nat} (hn : 0 < n) : List (Edge (n+r+4)) :=
  phase.map (image (phaseIndex hn))

def rel {n r : Nat} (a b : Fin (n+r+4)) : List (Edge (n+r+4)) :=
  [(a,b,reference (n:=n) (r:=r) 0),(a,b,reference (n:=n) (r:=r) 1)]

def sortedRel {n r : Nat} (a b : Fin (n+r+4)) : List (Edge (n+r+4)) :=
  if a.val ≤ b.val then rel (n:=n) (r:=r) a b else rel (n:=n) (r:=r) b a

def bank {n r : Nat} (slots : Slots n r) : List (Edge (n+r+4)) :=
  (List.finRange r).flatMap (fun j => rel (n:=n) (r:=r) (original (slots.owner j)) (complement j))

def boundedRows {n r : Nat} (slots : Slots n r) : Shape n → List (Edge (n+r+4))
  | .unit => []
  | .binary a b => sortedRel (n:=n) (r:=r) (dense slots a) (dense slots b)
  | .wide t => [(dense slots t.first,dense slots t.second,dense slots t.third)]

def outputTape {n r : Nat} (slots : Slots n r) (hn : 0 < n) (rows : List (Triple n)) :
    List (Triple (n+r+4)) :=
  (frame (r:=r) hn ++ bank slots ++ rows.flatMap (fun t => boundedRows slots (shape t))).map positive

theorem rel_simple {n r : Nat} (a b : Fin (n+r+4)) (ne : a ≠ b)
    (ha : a.val < n+r) (hb : b.val < n+r) (e : Edge (n+r+4)) (mem : e ∈ rel (n:=n) (r:=r) a b) :
    Simple e := by
  simp [rel] at mem
  rcases mem with rfl | rfl <;> refine ⟨ne,?_,?_⟩ <;> intro eq <;>
    have v := congrArg Fin.val eq <;> simp [reference] at v <;> omega

theorem body_simple {n r : Nat} (slots : Slots n r) (t : Triple n)
    (e : Edge (n+r+4)) (mem : e ∈ boundedRows slots (shape t)) : Simple e := by
  have checked := shape_check t
  cases h : shape t with
  | unit => simp [h,boundedRows] at mem
  | binary a b =>
    rw [h] at checked mem
    have ne := dense_distinct slots a b checked
    simp only [boundedRows,sortedRel] at mem
    split at mem
    · exact rel_simple _ _ ne (dense_low _ _) (dense_low _ _) _ mem
    · exact rel_simple _ _ (Ne.symm ne) (dense_low _ _) (dense_low _ _) _ mem
  | wide row =>
    rw [h] at checked mem
    simp [boundedRows] at mem
    subst e
    exact ⟨dense_distinct _ _ _ checked.1,dense_distinct _ _ _ checked.2.1,dense_distinct _ _ _ checked.2.2⟩

theorem positive_input_of_edges {n : Nat} (edges : List (Edge n)) (simple : ∀ e ∈ edges, Simple e)
    (kind : Kind) (hp : kind.positive = true) (he : kind.exact = false) :
    kind.wellFormed ⟨n,edges.map positive⟩ = true := by
  unfold Kind.wellFormed
  simp only [hp,he,Bool.not_true,Bool.false_or]
  apply List.all_eq_true.mpr
  intro t mem
  obtain ⟨e,found,rfl⟩ := List.mem_map.mp mem
  have facts := simple e found
  simp [positive,Triple.literals,Simple] at facts ⊢
  exact decide_eq_true facts

theorem output_positive {n r : Nat} (slots : Slots n r) (hn : 0 < n) (rows : List (Triple n))
    (kind : Kind) (hp : kind.positive = true) (he : kind.exact = false) :
    kind.wellFormed ⟨n+r+4,outputTape slots hn rows⟩ = true := by
  apply positive_input_of_edges _ _ kind hp he
  intro e mem
  rcases List.mem_append.mp mem with headerAndBank | body
  · rcases List.mem_append.mp headerAndBank with header | bind
    · obtain ⟨p,h,rfl⟩ := List.mem_map.mp header
      exact image_simple _ (phase_injective hn) (phase_simple p h)
    · obtain ⟨j,_,localMem⟩ := List.mem_flatMap.mp bind
      have a : (original (r:=r) (slots.owner j)).val < n+r := by
        have := (slots.owner j).isLt
        simp [original]
        omega
      have b : (complement (n:=n) j).val < n+r := Nat.add_lt_add_left j.isLt n
      have ne : original (r:=r) (slots.owner j) ≠ complement j := by
        intro eq
        have v := congrArg Fin.val eq
        have x := (slots.owner j).isLt
        simp [original,complement] at v
        omega
      exact rel_simple _ _ ne a b e localMem
  · obtain ⟨t,_,next⟩ := List.mem_flatMap.mp body
    exact body_simple slots t e next

def decode {n r : Nat} (w : Fin (n+r+4) → Bool) : Fin n → Bool := fun i => w (original i)

def lift {n r : Nat} (slots : Slots n r) (hn : 0 < n) (w : Fin n → Bool) (i : Fin (n+r+4)) : Bool :=
  if h : i.val < n then w ⟨i.val,h⟩
  else if h' : i.val < n+r then !(w (slots.owner ⟨i.val-n,by omega⟩))
  else if i.val = n+r then w ⟨0,hn⟩ else !(w ⟨0,hn⟩)

@[simp] theorem lift_original {n r : Nat} (slots : Slots n r) (hn : 0 < n) (w : Fin n → Bool)
    (i : Fin n) : lift slots hn w (original i) = w i := by
  simp [lift,original,i.isLt]

@[simp] theorem lift_complement {n r : Nat} (slots : Slots n r) (hn : 0 < n) (w : Fin n → Bool)
    (j : Fin r) : lift slots hn w (complement j) = !(w (slots.owner j)) := by
  have low : ¬ n+j.val < n := by omega
  have hi := Nat.add_lt_add_left j.isLt n
  simp [lift,complement,low,hi]

@[simp] theorem lift_reference {n r : Nat} (slots : Slots n r) (hn : 0 < n) (w : Fin n → Bool)
    (j : Fin 4) : lift slots hn w (reference j) = if j.val = 0 then w ⟨0,hn⟩ else !(w ⟨0,hn⟩) := by
  have low : ¬ n+r+j.val < n := by omega
  have hi : ¬ n+r+j.val < n+r := by omega
  simp [lift,reference,low,hi]

def Contract {n r : Nat} (slots : Slots n r) (hn : 0 < n) (w : Fin (n+r+4) → Bool) : Prop :=
  Fixed (w ∘ phaseIndex hn) ∧ ∀ j, w (complement j) = !(w (original (slots.owner j)))

theorem lift_contract {n r : Nat} (slots : Slots n r) (hn : 0 < n) (w : Fin n → Bool) :
    Contract slots hn (lift slots hn w) := by
  constructor
  · have i0 : phaseIndex (r:=r) hn 0 = original ⟨0,hn⟩ := rfl
    have i1 : phaseIndex (r:=r) hn 1 = reference 0 := rfl
    have i2 : phaseIndex (r:=r) hn 2 = reference 1 := rfl
    have i3 : phaseIndex (r:=r) hn 3 = reference 2 := rfl
    have i4 : phaseIndex (r:=r) hn 4 = reference 3 := rfl
    simp [Fixed,Function.comp_def,i0,i1,i2,i3,i4]
  · intro j
    simp

theorem lift_decode {n r : Nat} (slots : Slots n r) (hn : 0 < n) (w : Fin (n+r+4) → Bool)
    (contract : Contract slots hn w) : lift slots hn (decode w) = w := by
  funext i
  unfold lift
  split
  · rfl
  · split
    · rename_i below
      let j : Fin r := ⟨i.val-n,by omega⟩
      have atNeg : complement (n:=n) j = i := by apply Fin.ext; simp [complement,j]; omega
      exact (contract.2 j).symm.trans (congrArg w atNeg)
    · let j : Fin 5 := ⟨i.val-(n+r)+1,by have := i.isLt; omega⟩
      have atRef : phaseIndex (r:=r) hn j = i := by
        apply Fin.ext
        have hi : j.val ≠ 0 := by simp [j]
        simp [phaseIndex,reference,j,hi]
        omega
      have casesJ : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
        have hv : 0 < j.val := by simp [j]
        have bound := j.isLt
        rcases (show j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 by omega) with a | b | c | d
        · exact Or.inl (Fin.ext a)
        · exact Or.inr (Or.inl (Fin.ext b))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext c)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext d)))
      rcases casesJ with je | je | je | je
      · rw [← atRef,je]
        change (if n+r+0=n+r then _ else _) = _
        split
        · exact contract.1.1.symm
        · omega
      · rw [← atRef,je]
        change (if n+r+1=n+r then _ else _) = _
        rw [ite_eq_right (by omega : n+r+1 ≠ n+r)]
        exact contract.1.2.1.symm
      · rw [← atRef,je]
        change (if n+r+2=n+r then _ else _) = _
        rw [ite_eq_right (by omega : n+r+2 ≠ n+r)]
        exact contract.1.2.2.1.symm
      · rw [← atRef,je]
        change (if n+r+3=n+r then _ else _) = _
        rw [ite_eq_right (by omega : n+r+3 ≠ n+r)]
        exact contract.1.2.2.2.symm

theorem dense_semantics {n r : Nat} (slots : Slots n r) (hn : 0 < n) (w : Fin (n+r+4) → Bool)
    (contract : Contract slots hn w) (l : Literal n)
    (covered : l.positive = false → ∃ j, slots.find l.index = some j) :
    w (dense slots l) = l.eval (decode w) := by
  cases sign : l.positive
  · obtain ⟨j,found⟩ := covered sign
    simp [dense,sign,found,Literal.eval,decode,contract.2,slots.agreement _ _ found]
  · simp [dense,sign,Literal.eval,decode]

end NPFormal.PositiveNaeDense
