import NPFormal.Hamiltonian.RootedPermutation
import NPFormal.HamiltonianEncoding
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PathCycleSemantics
open PermutationMatrix

def steps {n : Nat} (adjacent : Fin n → Fin n → Bool) (p : Permutation n) : Prop :=
  ∀ i j : Fin n, j.val=i.val+1 → adjacent (p.val i) (p.val j)=true

def direction {n : Nat} (directed : Bool) (p : Permutation n) : Prop :=
  directed=false → ∀ i j : Fin n, i.val=0 → j.val+1=n → 2≤n → (p.val i).val<(p.val j).val

def problem : Problem where
  Instance := HamiltonianEncoding.Instance
  Witness g := Permutation g.n
  valid g p := steps g.adjacent p ∧ direction g.directed p

def attachment {n : Nat} (adjacent : Fin n → Fin n → Bool) (outgoing incoming : Fin n → Bool) :
    Fin (n+1) → Fin (n+1) → Bool :=
  Fin.cases (Fin.cases false outgoing) (fun u => Fin.cases (incoming u) (adjacent u))

def head (n : Nat) (positive : 0<n) : Fin n := ⟨0,positive⟩
def tail (n : Nat) (positive : 0<n) : Fin n := ⟨n-1,by omega⟩
def rootOK {n : Nat} (positive : 0<n) (outgoing incoming : Fin n → Bool)
    (p : Permutation n) : Prop :=
  outgoing (p.val (head n positive))=true ∧ incoming (p.val (tail n positive))=true

private theorem next_root (n : Nat) (positive : 0<n) :
    HamiltonianMatrix.next (0 : Fin (n+1))=(head n positive).succ := by
  apply Fin.ext
  change 1%(n+1)=1
  exact Nat.mod_eq_of_lt (by omega)

private theorem next_succ {n : Nat} (i j : Fin n) (step : j.val=i.val+1) :
    HamiltonianMatrix.next i.succ=j.succ := by
  apply Fin.ext
  change (i.val+1+1)%(n+1)=j.val+1
  have bound := j.isLt
  rw [Nat.mod_eq_of_lt (by omega : i.val+1+1<n+1)]
  omega

private theorem next_last {n : Nat} (i : Fin n) (last : i.val+1=n) :
    HamiltonianMatrix.next i.succ=0 := by
  apply Fin.ext
  change (i.val+1+1)%(n+1)=0
  rw [last,Nat.mod_self]

theorem traversal {n : Nat} (positive : 0<n) (adjacent : Fin n → Fin n → Bool)
    (outgoing incoming : Fin n → Bool) (p : Permutation n) :
    HamiltonianMatrix.Traversal (attachment adjacent outgoing incoming) (RootedPermutation.add p).val.val
      ↔ steps adjacent p ∧ rootOK positive outgoing incoming p := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i j successor
      have step := h i.succ
      rw [next_succ i j successor] at step
      exact step
    · have step := h 0
      rw [next_root n positive] at step
      exact step
    · have step := h (tail n positive).succ
      rw [next_last _ (by change n-1+1=n; omega)] at step
      exact step
  · rintro ⟨path,first,last⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [next_root n positive]
      exact first
    · by_cases before : j.val+1<n
      · let k : Fin n := ⟨j.val+1,before⟩
        rw [next_succ j k rfl]
        exact path j k rfl
      · have final : j.val+1=n := by have bound := j.isLt; omega
        rw [next_last j final]
        have same : j=tail n positive := Fin.ext (by change j.val=n-1; omega)
        rw [same]
        exact last

theorem orientation {n : Nat} (large : 2≤n) (p : Permutation n) :
    HamiltonianMatrix.Oriented (by omega : 2≤n+1) (RootedPermutation.add p).val.val ↔
      direction false p := by
  have positive : 0<n := by omega
  have first : HamiltonianMatrix.first (n+1) (by omega)=(head n positive).succ := rfl
  have last : HamiltonianMatrix.last (n+1) (by omega)=(tail n positive).succ := by
    apply Fin.ext
    change n+1-1=n-1+1
    omega
  unfold HamiltonianMatrix.Oriented
  rw [first,last,RootedPermutation.add_succ,RootedPermutation.add_succ]
  change (p.val (head n positive)).val+1<(p.val (tail n positive)).val+1 ↔ _
  constructor
  · intro good _ i j hi hj _
    have ih : i=head n positive := Fin.ext hi
    have jt : j=tail n positive := Fin.ext (by change j.val=n-1; omega)
    rw [ih,jt]
    omega
  · intro h
    have good := h rfl (head n positive) (tail n positive) rfl (by change n-1+1=n; omega) large
    omega

def withAttachments (g : HamiltonianEncoding.Instance) (outgoing incoming : Fin g.n → Bool) :
    HamiltonianEncoding.Instance :=
  ⟨g.n+1,g.directed,attachment g.adjacent outgoing incoming⟩

def minimumOrder (directed : Bool) : Nat := if directed then 2 else 3

/-- For arbitrary root masks, a cycle corresponds exactly to an ordinary
    canonical source path whose endpoints meet those masks. -/
def withAttachmentsWitnesses (g : HamiltonianEncoding.Instance)
    (outgoing incoming : Fin g.n → Bool) (large : minimumOrder g.directed≤g.n+1) :
    WitnessEquiv {p : Solutions problem g // rootOK (by unfold minimumOrder at large; split at large <;> omega)
        outgoing incoming p.val}
      (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming)) := by
  have largeNative : (if g.directed then 2 else 3)≤g.n+1 := large
  have positive : 0<g.n := by unfold minimumOrder at large; split at large <;> omega
  have two : 2≤g.n+1 := by omega
  let path := fun p : Permutation g.n =>
    steps g.adjacent p ∧ direction g.directed p ∧ rootOK positive outgoing incoming p
  let cycle := fun p : RootedPermutation.Rooted g.n =>
    HamiltonianEncoding.accepts (withAttachments g outgoing incoming) p.val
  have bridge (p : Permutation g.n) : path p ↔ cycle (RootedPermutation.add p) := by
    have directedness :
        (g.directed=false → HamiltonianMatrix.Oriented two (RootedPermutation.add p).val.val)
          ↔ direction g.directed p := by
      by_cases undirected : g.directed=false
      · have enough : 2≤g.n := by simp [minimumOrder,undirected] at large; omega
        rw [undirected]
        exact ⟨fun h => (orientation enough p).mp (h rfl),fun h _ => (orientation enough p).mpr h⟩
      · simp [direction,undirected]
    have root : HamiltonianMatrix.Rooted two (RootedPermutation.add p).val.val := rfl
    have good := traversal positive g.adjacent outgoing incoming p
    change path p ↔
      (if h : (if g.directed then 2 else 3)≤g.n+1 then
        HamiltonianMatrix.Valid (attachment g.adjacent outgoing incoming) g.directed h
          (RootedPermutation.add p).val else False)
    simp only [dite_eq_left largeNative,HamiltonianMatrix.Valid,root,true_and,good,directedness,path]
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
  let packPath : WitnessEquiv {p : Solutions problem g // rootOK positive outgoing incoming p.val}
      {p : Permutation g.n // path p} := {
    encode p := ⟨p.val.val,p.val.property.1,p.val.property.2,p.property⟩
    decode p := ⟨⟨p.val,p.property.1,p.property.2.1⟩,p.property.2.2⟩
    decode_encode _ := rfl
    encode_decode _ := rfl }
  let packCycle : WitnessEquiv {p : RootedPermutation.Rooted g.n // cycle p}
      (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming)) := {
    encode p := ⟨p.val.val,p.property⟩
    decode p := ⟨⟨p.val,by
      have h := p.property
      change (if h : (if g.directed then 2 else 3)≤g.n+1 then
        HamiltonianMatrix.Valid (attachment g.adjacent outgoing incoming) g.directed h p.val else False) at h
      rw [dite_eq_left largeNative] at h
      exact h.1⟩,p.property⟩
    decode_encode _ := rfl
    encode_decode _ := rfl }
  exact (packPath.trans ((RootedPermutation.witnesses g.n).restrict path cycle bridge)).trans packCycle

def universal (g : HamiltonianEncoding.Instance) : HamiltonianEncoding.Instance :=
  withAttachments g (fun _ => true) (fun _ => true)

def universalWitnesses (g : HamiltonianEncoding.Instance) (large : minimumOrder g.directed≤g.n+1) :
    WitnessEquiv (Solutions problem g) (Solutions HamiltonianEncoding.problem (universal g)) :=
  ({ encode := fun w => ⟨w,rfl,rfl⟩
     decode := Subtype.val
     decode_encode := fun _ => rfl
     encode_decode := fun _ => rfl } :
     WitnessEquiv (Solutions problem g) {p : Solutions problem g // rootOK
        (by unfold minimumOrder at large; split at large <;> omega) (fun _ => true) (fun _ => true) p.val}
  ).trans (withAttachmentsWitnesses g _ _ large)

end NPFormal.PathCycleSemantics
