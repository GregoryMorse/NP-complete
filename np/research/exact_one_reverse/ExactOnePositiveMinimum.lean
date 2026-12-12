import ExactOneTerminals
import Init.Data.List.Perm

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactOnePositiveMinimum

inductive Slot (n r q : Nat) where
  | retained (i : Fin n)
  | complement (j : Fin r)
  | reference (k : Fin q)

structure Row (n r q : Nat) where
  first : Slot n r q
  second : Slot n r q
  third : Slot n r q

def Row.slots {n r q : Nat} (row : Row n r q) := [row.first,row.second,row.third]

def holds {n r q : Nat} (row : Row n r q) (word : Slot n r q → Bool) : Bool :=
  ExactOneTerminals.triple (word row.first) (word row.second) (word row.third)

def lift {n r q : Nat} (owner : Fin r → Fin n) (constants : Fin q → Bool) (x : Fin n → Bool) :
    Slot n r q → Bool
  | .retained i => x i
  | .complement j => !(x (owner j))
  | .reference k => constants k

def Collapses {n r q : Nat} (rows : List (Row n r q)) (owner : Fin r → Fin n) : Prop :=
  ∀ w, (∀ row ∈ rows, holds row w = true) →
    ∀ j, w (.complement j) = !(w (.retained (owner j)))

def LiftsAll {n r q : Nat} (rows : List (Row n r q))
    (owner : Fin r → Fin n) (constants : Fin q → Bool) : Prop :=
  ∀ x row, row ∈ rows → holds row (lift owner constants x) = true

private inductive Role where
  | retained | complement | off | on
  deriving DecidableEq

private def Role.isComplement : Role → Bool
  | .complement => true
  | _ => false

private def role {n r q : Nat} (constants : Fin q → Bool) : Slot n r q → Role
  | .retained _ => .retained
  | .complement _ => .complement
  | .reference k => if constants k then .on else .off

private def zero : Role → Bool
  | .complement | .on => true
  | .retained | .off => false

private def one : Role → Bool
  | .retained | .on => true
  | .complement | .off => false

private def decoyBit : Role → Bool
  | .on | .off => true
  | .retained | .complement => false

private def decoy {n r q : Nat} : Slot n r q → Bool
  | .reference _ => true
  | .retained _ | .complement _ => false

private def complementary {n r q : Nat} : Slot n r q → Option (Fin r)
  | .complement j => some j
  | .retained _ | .reference _ => none

private def markers {n r q : Nat} (row : Row n r q) : List (Fin (r+1)) :=
  (row.slots.filterMap complementary).map Fin.castSucc ++
    (if holds row decoy then [] else [Fin.last r])

private theorem roles (a b c : Role) :
    ExactOneTerminals.triple (zero a) (zero b) (zero c) = true →
    ExactOneTerminals.triple (one a) (one b) (one c) = true →
    let refutes := !(ExactOneTerminals.triple (decoyBit a) (decoyBit b) (decoyBit c))
    ([a,b,c].filter Role.isComplement).length + (if refutes then 1 else 0) = 1 ∧
      (refutes = true → Role.off ∈ [a,b,c] ∧ Role.on ∈ [a,b,c]) := by
  cases a <;> cases b <;> cases c <;>
    simp only [List.mem_cons,List.mem_nil_iff,or_false] <;> decide

private theorem marker_shape {n r q : Nat} (row : Row n r q)
    (owner : Fin r → Fin n) (constants : Fin q → Bool)
    (lo : holds row (lift owner constants (fun _ => false)) = true)
    (hi : holds row (lift owner constants (fun _ => true)) = true) :
    (markers row).length = 1 ∧
      (holds row decoy = false → Role.off ∈ row.slots.map (role constants) ∧
        Role.on ∈ row.slots.map (role constants)) := by
  have zeroEq (v : Slot n r q) : zero (role constants v) = lift owner constants (fun _ => false) v := by
    cases v with
    | retained i => rfl
    | complement j => rfl
    | reference k => cases h : constants k <;> simp [zero,role,lift,h]
  have oneEq (v : Slot n r q) : one (role constants v) = lift owner constants (fun _ => true) v := by
    cases v with
    | retained i => rfl
    | complement j => rfl
    | reference k => cases h : constants k <;> simp [one,role,lift,h]
  have decoyEq (v : Slot n r q) : decoyBit (role constants v) = decoy v := by
    cases v with
    | retained i => rfl
    | complement j => rfl
    | reference k => cases h : constants k <;> simp [decoyBit,role,decoy,h]
  have markerCount (vs : List (Slot n r q)) :
      (vs.filterMap complementary).length = ((vs.map (role constants)).filter Role.isComplement).length := by
    induction vs with
    | nil => rfl
    | cons h t ih =>
      cases h with
      | retained i => simpa [List.filterMap_cons,List.filter_cons,complementary,role,Role.isComplement] using ih
      | complement j => simp [List.filterMap_cons,List.filter_cons,complementary,role,Role.isComplement,ih]
      | reference k =>
        cases h : constants k <;>
          simpa [List.filterMap_cons,List.filter_cons,complementary,role,Role.isComplement,h] using ih
  have shape := roles (role constants row.first) (role constants row.second) (role constants row.third)
  simp only [zeroEq,oneEq,decoyEq] at shape
  have facts := shape lo hi
  change ((row.slots.map (role constants)).filter Role.isComplement).length +
    (if !holds row decoy then 1 else 0) = 1 ∧
    (!holds row decoy = true → Role.off ∈ row.slots.map (role constants) ∧
      Role.on ∈ row.slots.map (role constants)) at facts
  rw [← markerCount] at facts
  cases h : holds row decoy with
  | false => simpa [markers,h] using facts
  | true => simpa [markers,h] using facts

private theorem complement_present {n r q : Nat} (rows : List (Row n r q)) (owner : Fin r → Fin n)
    (constants : Fin q → Bool) (lifts : LiftsAll rows owner constants)
    (collapses : Collapses rows owner) (j : Fin r) :
    ∃ row ∈ rows, Slot.complement j ∈ row.slots := by
  apply Classical.byContradiction
  intro absent
  let w : Slot n r q → Bool
    | .complement k => decide (k ≠ j)
    | .retained _ => false
    | .reference k => constants k
  have same (row : Row n r q) (present : row ∈ rows) (v : Slot n r q) (loc : v ∈ row.slots) :
      w v = lift owner constants (fun _ => false) v := by
    cases v with
    | retained i => rfl
    | reference k => rfl
    | complement k =>
      have h : k ≠ j := fun eq => absent ⟨row,present,eq ▸ loc⟩
      simp [w,h,lift]
  have accept (row : Row n r q) (mem : row ∈ rows) : holds row w = true := by
    unfold holds
    rw [same row mem _ (by simp [Row.slots]), same row mem _ (by simp [Row.slots]),
      same row mem _ (by simp [Row.slots])]
    exact lifts _ _ mem
  have bad := collapses w accept j
  simp [w] at bad

private theorem anchor_present {n r q : Nat} (rows : List (Row n r q)) (owner : Fin r → Fin n)
    (collapses : Collapses rows owner) (positive : 0 < r) :
    ∃ row ∈ rows, holds row decoy = false := by
  apply Classical.byContradiction
  intro absent
  have accept (row : Row n r q) (mem : row ∈ rows) : holds row decoy = true := by
    cases h : holds row decoy
    · exact False.elim (absent ⟨row,mem,h⟩)
    · rfl
  have bad := collapses decoy accept ⟨0,positive⟩
  simp [decoy] at bad

theorem minima {n r q : Nat} (rows : List (Row n r q)) (owner : Fin r → Fin n)
    (constants : Fin q → Bool) (lifts : LiftsAll rows owner constants)
    (collapses : Collapses rows owner) (positive : 0 < r) :
    r+1 ≤ rows.length ∧ 2 ≤ q := by
  obtain ⟨anchor,mem,bad⟩ := anchor_present rows owner collapses positive
  have size (row : Row n r q) (present : row ∈ rows) :=
    marker_shape row owner constants (lifts _ _ present) (lifts _ _ present)
  have length (rs : List (Row n r q)) (included : rs ⊆ rows) :
      (rs.flatMap markers).length = rs.length := by
    induction rs with
    | nil => rfl
    | cons row rest ih =>
      have head := (size row (included (by simp))).1
      have tail := ih (fun _ h => included (List.mem_cons_of_mem _ h))
      simp [List.flatMap_cons,head,tail,Nat.add_comm]
  have cover (i : Fin (r+1)) (_ : i ∈ List.finRange (r+1)) : i ∈ rows.flatMap markers := by
    refine List.mem_flatMap.mpr ?_
    by_cases h : i.val < r
    · let j : Fin r := ⟨i.val,h⟩
      obtain ⟨row,present,occurs⟩ := complement_present rows owner constants lifts collapses j
      have cast : Fin.castSucc j = i := Fin.ext rfl
      refine ⟨row,present,List.mem_append_left _ ?_⟩
      exact List.mem_map.mpr ⟨j,List.mem_filterMap.mpr ⟨.complement j,occurs,rfl⟩,cast⟩
    · have eq : i = Fin.last r := by
        apply Fin.ext
        have hi := i.isLt
        simp [Fin.last]
        omega
      exact ⟨anchor,mem,by simp [markers,bad,eq]⟩
  have minRows := (List.nodup_finRange (r+1)).length_le_of_subset cover
  rw [List.length_finRange,length rows (fun _ h => h)] at minRows
  have flags := (size anchor mem).2 bad
  obtain ⟨f,_,off⟩ := List.mem_map.mp flags.1
  obtain ⟨t,_,on⟩ := List.mem_map.mp flags.2
  have refOff (v : Slot n r q) (h : role constants v = .off) : ∃ k, constants k = false := by
    cases v <;> simp [role] at h
    rename_i k
    exact ⟨k,h⟩
  have refOn (v : Slot n r q) (h : role constants v = .on) : ∃ k, constants k = true := by
    cases v <;> simp [role] at h
    rename_i k
    exact ⟨k,h⟩
  obtain ⟨i,hi⟩ := refOff f off
  obtain ⟨j,hj⟩ := refOn t on
  have different : i.val ≠ j.val := by
    intro eq
    rw [Fin.ext eq, hj] at hi
    contradiction
  have lo := i.isLt
  have hi := j.isLt
  exact ⟨minRows,by omega⟩

def guards {n r : Nat} (owner : Fin r → Fin n) : List (Row n r 2) :=
  ⟨.reference 0,.reference 0,.reference 1⟩ ::
    (List.finRange r).map (fun j => ⟨.retained (owner j),.complement j,.reference 0⟩)

theorem guards_size {n r : Nat} (owner : Fin r → Fin n) : (guards owner).length = r+1 := by
  simp [guards]

private theorem anchor_truth (a b : Bool) :
    ExactOneTerminals.triple a a b = true ↔ a = false ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem binding_truth (a b : Bool) :
    ExactOneTerminals.triple a b false = true ↔ b = !a := by
  cases a <;> cases b <;> decide

theorem guards_lift {n r : Nat} (owner : Fin r → Fin n) :
    LiftsAll (guards owner) owner (fun k => k.val == 1) := by
  intro x row mem
  simp only [guards,List.mem_cons] at mem
  rcases mem with rfl | bindings
  · rfl
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp bindings
    change ExactOneTerminals.triple (x (owner j)) (!(x (owner j))) false = true
    exact (binding_truth _ _).mpr rfl

theorem guards_collapse {n r : Nat} (owner : Fin r → Fin n) :
    Collapses (guards owner) owner := by
  intro w sat j
  have header := sat ⟨.reference 0,.reference 0,.reference 1⟩ (by simp [guards])
  have off : w (.reference 0) = false := ((anchor_truth _ _).mp header).1
  have binding := sat ⟨.retained (owner j),.complement j,.reference 0⟩ (by
    simp only [guards,List.mem_cons]
    exact Or.inr (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))
  change ExactOneTerminals.triple (w (.retained (owner j))) (w (.complement j)) (w (.reference 0)) = true at binding
  rw [off] at binding
  exact (binding_truth _ _).mp binding

end NPFormal.ExactOnePositiveMinimum
