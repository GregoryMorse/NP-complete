import NPFormal.Hamiltonian.PathCycleConstants
import NPFormal.FiniteGraphCounts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PathCycleSemantics
open HamiltonianBounds

def maskSize {n : Nat} (mask : Fin n → Bool) : Nat := ((List.finRange n).filter mask).length

private theorem sum_active {A : Type} (xs : List A) (active : A → Bool) (size : A → Nat) :
    (xs.map (fun i => (if active i then 1 else 0)+size i)).sum =
      (xs.filter active).length+(xs.map size).sum := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    cases h : active i <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,h,Bool.false_eq_true,ite_false,ite_true,
        List.length_cons,ih] <;> omega

theorem masked_arcs {n : Nat} (adjacent : Fin n → Fin n → Bool) (outgoing incoming : Fin n → Bool) :
    (arcs (attachment adjacent outgoing incoming)).length =
      (arcs adjacent).length+maskSize outgoing+maskSize incoming := by
  let joined := attachment adjacent outgoing incoming
  let row {m : Nat} (a : Fin m → Fin m → Bool) (u : Fin m) :=
    ((List.finRange m).filter (fun v => u != v && a u v)).length
  have arcSum {m : Nat} (a : Fin m → Fin m → Bool) :
      (arcs a).length=((List.finRange m).map (row a)).sum := by
    simp only [arcs,List.length_flatMap,List.length_map]
    rfl
  have root : row joined 0=maskSize outgoing := by
    have nonzero (v : Fin n) : ((0 : Fin (n+1)) != v.succ)=true :=
      bne_iff_ne.mpr (Ne.symm (RootedPermutation.succ_not_zero v))
    simp [row,List.finRange_succ,List.filter_map,Function.comp_def,joined,attachment,nonzero,maskSize]
  have old (u : Fin n) : row joined u.succ=(if incoming u then 1 else 0)+row adjacent u := by
    have shifted (v : Fin n) : (u.succ != v.succ)=(u != v) := by
      by_cases same : u=v
      · subst v
        simp
      · have different : u.succ≠v.succ := by
          intro equal
          apply same
          apply Fin.ext
          have values := congrArg Fin.val equal
          change u.val+1=v.val+1 at values
          omega
        rw [bne_iff_ne.mpr different,bne_iff_ne.mpr same]
    cases mask : incoming u <;>
      simp [row,List.finRange_succ,List.filter_map,Function.comp_def,joined,attachment,
        RootedPermutation.succ_not_zero,shifted,mask,Nat.add_comm]
  change (arcs joined).length=_
  rw [arcSum,arcSum]
  conv =>
    lhs
    rw [List.finRange_succ,List.map_cons,List.sum_cons,root,List.map_map]
  have sizes : (List.finRange n).map (row joined ∘ Fin.succ) =
      (List.finRange n).map (fun u => (if incoming u then 1 else 0)+row adjacent u) := by
    apply List.map_congr_left
    exact fun u _ => old u
  rw [sizes,sum_active]
  simp [maskSize,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem symmetric_masked {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v,adjacent u v=adjacent v u) (mask : Fin n → Bool) :
    ∀ u v,attachment adjacent mask mask u v=attachment adjacent mask mask v u := by
  intro u v
  refine Fin.cases ?_ (fun x => ?_) u <;> refine Fin.cases ?_ (fun y => ?_) v
  · rfl
  · rfl
  · rfl
  · exact symmetric x y

theorem masked_edges {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v,adjacent u v=adjacent v u) (mask : Fin n → Bool) :
    (FiniteGraphCounts.edges (attachment adjacent mask mask)).length =
      (FiniteGraphCounts.edges adjacent).length+maskSize mask := by
  have old := FiniteGraphCounts.doubled adjacent symmetric
  have new := FiniteGraphCounts.doubled _ (symmetric_masked adjacent symmetric mask)
  have total := masked_arcs adjacent mask mask
  omega

private theorem fullSize (n : Nat) : maskSize (fun _ : Fin n => true)=n := by
  unfold maskSize
  rw [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_finRange]

theorem universal_arcs {n : Nat} (adjacent : Fin n → Fin n → Bool) :
    (arcs (attachment adjacent (fun _ => true) (fun _ => true))).length=(arcs adjacent).length+2*n := by
  have counts := masked_arcs adjacent (fun _ => true) (fun _ => true)
  simp only [fullSize] at counts
  omega

theorem symmetric_universal {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v,adjacent u v=adjacent v u) :
    ∀ u v,attachment adjacent (fun _ => true) (fun _ => true) u v=
      attachment adjacent (fun _ => true) (fun _ => true) v u :=
  symmetric_masked adjacent symmetric _

theorem universal_edges {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v,adjacent u v=adjacent v u) :
    (FiniteGraphCounts.edges (attachment adjacent (fun _ => true) (fun _ => true))).length=
      (FiniteGraphCounts.edges adjacent).length+n := by
  simpa only [fullSize] using masked_edges adjacent symmetric (fun _ => true)

theorem parameters (g : HamiltonianEncoding.Instance)
    (symmetric : g.directed=false → ∀ u v,g.adjacent u v=g.adjacent v u) :
    let t := output g
    t.directed=g.directed ∧
    t.n=(if minimumOrder g.directed≤g.n+1 then g.n+1 else minimumOrder g.directed) ∧
    (g.directed=true → (arcs t.adjacent).length=
      if 0<g.n then (arcs g.adjacent).length+2*g.n else 2) ∧
    (g.directed=false → (FiniteGraphCounts.edges t.adjacent).length=
      if 2≤g.n then (FiniteGraphCounts.edges g.adjacent).length+g.n else 3) := by
  dsimp only
  by_cases enough : minimumOrder g.directed≤g.n+1
  · have shape : output g=universal g := by unfold output; rw [ite_eq_left enough]
    rw [shape]
    refine ⟨rfl,(ite_eq_left enough).symm,?_,?_⟩
    · intro directed
      have positive : 0<g.n := by simp [minimumOrder,directed] at enough; omega
      rw [ite_eq_left positive]
      exact universal_arcs g.adjacent
    · intro undirected
      have large : 2≤g.n := by simp [minimumOrder,undirected] at enough; omega
      rw [ite_eq_left large]
      exact universal_edges g.adjacent (symmetric undirected)
  · have shape : output g=constant g.directed := by unfold output; rw [ite_eq_right enough]
    rw [shape]
    refine ⟨rfl,(ite_eq_right enough).symm,?_,?_⟩
    · intro directed
      have small : ¬0<g.n := by simp [minimumOrder,directed] at enough; omega
      rw [ite_eq_right small,directed]
      exact (by decide : (arcs (constant true).adjacent).length=2)
    · intro undirected
      have small : ¬2≤g.n := by simp [minimumOrder,undirected] at enough; omega
      rw [ite_eq_right small,undirected]
      exact (by decide : (FiniteGraphCounts.edges (constant false).adjacent).length=3)

end NPFormal.PathCycleSemantics
