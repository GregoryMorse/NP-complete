import NPFormal.WeightedTours
import NPFormal.FinitePairCounts
import NPFormal.Numeric.SelectedSums
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SortedTourMask
open PermutationMatrix HamiltonianMatrix TraversalNeighbors

def key {n : Nat} (a b : Fin n) : Fin n × Fin n :=
  if a.val<b.val then (a,b) else (b,a)

theorem key_symm {n : Nat} (a b : Fin n) : key a b=key b a := by
  by_cases same : a=b
  · subst b
    rfl
  have different : a.val≠b.val := fun h => same (Fin.ext h)
  by_cases ordered : a.val<b.val
  · simp [key,ordered,show ¬b.val<a.val by omega]
  · simp [key,ordered,show b.val<a.val by omega]

theorem key_eq {n : Nat} {a b c d : Fin n} (same : key a b=key c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  unfold key at same
  split at same <;> split at same <;> simp only [Prod.mk.injEq] at same
  · exact Or.inl same
  · exact Or.inr same
  · exact Or.inr ⟨same.2,same.1⟩
  · exact Or.inl ⟨same.2,same.1⟩

theorem key_mem {n : Nat} (a b : Fin n) (different : a≠b) : key a b∈pairs n := by
  have values : a.val≠b.val := fun h => different (Fin.ext h)
  by_cases less : a.val<b.val
  · rw [key,ite_eq_left less]
    exact (mem_pairs n a b).mpr less
  · rw [key,ite_eq_right less]
    exact (mem_pairs n b a).mpr (by omega)

def edges {n : Nat} (p : Permutation n) : List (Fin n × Fin n) :=
  (List.finRange n).map fun i => key (p.val i) (p.val (next i))

theorem edges_nodup {n : Nat} (large : 3≤n) (p : Permutation n) : (edges p).Nodup := by
  apply (List.nodup_finRange n).map
  intro i j different same
  rcases key_eq same with straight | crossed
  · exact different (p.property.1 _ _ straight.1)
  · have eq₁ := p.property.1 _ _ crossed.1
    have eq₂ := p.property.1 _ _ crossed.2
    exact next_next_ne large j ((congrArg next eq₁).symm.trans eq₂)

def adjacent {n : Nat} (p : Permutation n) (a b : Fin n) : Bool :=
  (edges p).contains (key a b)

theorem symmetric {n : Nat} (p : Permutation n) (a b : Fin n) : adjacent p a b=adjacent p b a := by
  rw [adjacent,adjacent,key_symm a b]

theorem edge_step {n : Nat} (p : Permutation n) (i : Fin n) :
    adjacent p (p.val i) (p.val (next i))=true :=
  List.contains_iff_mem.mpr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)

theorem neighbors {n : Nat} (large : 3≤n) (p : Permutation n) (i v : Fin n) :
    adjacent p (p.val i) v=true ↔ v=p.val (next i) ∨ v=p.val (previous i) := by
  constructor
  · intro edge
    obtain ⟨j,_,same⟩ := List.mem_map.mp (List.contains_iff_mem.mp edge)
    rcases key_eq same with ⟨first,last⟩ | ⟨first,last⟩
    · have ij := p.property.1 _ _ first
      exact Or.inl (last.symm.trans (congrArg (fun k => p.val (next k)) ij))
    · have ji := p.property.1 _ _ last
      have prev := (congrArg previous ji).symm.trans (previous_next (by omega) j)
      exact Or.inr (first.symm.trans (congrArg p.val prev.symm))
  · rintro (rfl | rfl)
    · exact edge_step p i
    · rw [symmetric p]
      have h := edge_step p (previous i)
      rwa [next_previous (by omega)] at h

def selected {n : Nat} (p : Permutation n) : List (Fin n × Fin n) :=
  (pairs n).filter (fun e => (edges p).contains e)

theorem pairs_distinct (n : Nat) : (pairs n).Nodup := by
  unfold pairs
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => ((List.nodup_finRange n).filter _).map _
    (fun _ _ ne eq => ne (congrArg Prod.snd eq)),?_⟩
  apply (List.nodup_finRange n).imp
  intro u v distinct a ha b hb eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact distinct (congrArg Prod.fst eq)

theorem selected_perm {n : Nat} (large : 3≤n) (p : Permutation n) :
    (selected p).Perm (edges p) := by
  apply (List.perm_ext_iff_of_nodup ((pairs_distinct n).filter _) (edges_nodup large p)).mpr
  intro e
  change e∈(pairs n).filter (fun e => (edges p).contains e) ↔ _
  rw [List.mem_filter,List.contains_iff_mem]
  refine ⟨And.right,fun m => ⟨?_,m⟩⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact key_mem _ _ (fun eq => next_ne (by omega) i ((p.property.1 _ _ eq).symm))

theorem selected_count {n : Nat} (large : 3≤n) (p : Permutation n) : (selected p).length=n :=
  (selected_perm large p).length_eq.trans (by simp [edges])

theorem weighted_sum (g : WeightedTours.Instance) (large : 3≤g.n) (p : Permutation g.n) :
    ((selected p).map (fun (u,v) => g.weight u v)).sum=WeightedTours.cost g p := by
  have reordered := (selected_perm large p).map (fun (u,v) => g.weight u v)
  have h := SelectedSums.permutation_mass reordered
  rw [h]
  unfold edges WeightedTours.cost FiniteRegions.mass
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  change g.weight (key (p.val i) (p.val (next i))).1 (key (p.val i) (p.val (next i))).2=_
  unfold key
  split
  · rfl
  · exact g.symmetric _ _

theorem selected_adjacency {n : Nat} (large : 3≤n) (p q : Permutation n)
    (same : selected p=selected q) : adjacent p=adjacent q := by
  have membership : (edges p).Perm (edges q) :=
    (selected_perm large p).symm.trans (same.symm ▸ selected_perm large q)
  funext a b
  apply Bool.eq_iff_iff.mpr
  exact List.contains_iff_mem.trans (membership.mem_iff.trans List.contains_iff_mem.symm)

theorem at_next {n k : Nat} (good : k+1<n) :
    next (⟨k,by omega⟩ : Fin n)=(⟨k+1,good⟩ : Fin n) :=
  Fin.ext (Nat.mod_eq_of_lt good)

/-- The production edge bits drop orientation and cyclic shifts. Rooting
    and the smaller-first-neighbor condition make their inverse unique. -/
theorem selected_injective {n : Nat} (large : 3≤n) (p q : Permutation n)
    (hp : Rooted (by omega) p.val) (hq : Rooted (by omega) q.val)
    (op : Oriented (by omega) p.val) (oq : Oriented (by omega) q.val)
    (same : selected p=selected q) : p=q := by
  have maps := selected_adjacency large p q same
  have traverse : Traversal (adjacent p) q.val := by
    rw [maps]
    exact edge_step q
  let z := zero n (by omega)
  have root : p.val z=q.val z := hp.trans hq.symm
  have localNeighbors (v : Fin n) (edge : adjacent p (q.val z) v=true) :=
    (neighbors large p z v).mp (root.symm ▸ edge)
  have first : p.val (first n (by omega))=q.val (first n (by omega)) := by
    rcases TraversalNeighbors.degree_two large (adjacent p) (symmetric p) q traverse z _ _ localNeighbors with f | f
    · have h := f.1.symm
      rwa [show next z=first n (by omega) from next_zero (by omega)] at h
    · have ⟨before,after⟩ := f
      rw [show next z=first n (by omega) from next_zero (by omega),
        show previous z=last n (by omega) from previous_zero (by omega)] at before after
      unfold Oriented at op oq
      rw [before,after] at oq
      omega
  have consecutive (k : Nat) : ∀ h : k+1<n,
      p.val ⟨k,by omega⟩=q.val ⟨k,by omega⟩ ∧ p.val ⟨k+1,h⟩=q.val ⟨k+1,h⟩ := by
    induction k with
    | zero => intro _; exact ⟨root,first⟩
    | succ k ih =>
      intro h
      let a : Fin n := ⟨k,by omega⟩
      let b : Fin n := ⟨k+1,by omega⟩
      let c : Fin n := ⟨k+2,by omega⟩
      obtain ⟨before,here⟩ := ih (by omega)
      have prev : previous b=a := by
        have step : next a=b := at_next b.isLt
        rw [← step,previous_next (by omega)]
      have after : next b=c := at_next c.isLt
      have arc := traverse b
      change p.val b=q.val b at here
      rw [← here,after] at arc
      refine ⟨here,?_⟩
      rcases (neighbors large p b (q.val c)).mp arc with forward | backward
      · rw [after] at forward
        exact forward.symm
      · rw [prev] at backward
        have equal : c=a := q.property.1 _ _ (backward.trans before)
        have impossible := congrArg Fin.val equal
        change k+2=k at impossible
        omega
  apply Subtype.ext
  funext i
  by_cases zero : i.val=0
  · have eq : i=z := Fin.ext zero
    simpa [eq] using root
  · have before : i.val-1+1<n := by have := i.isLt; omega
    let b : Fin n := ⟨i.val-1+1,before⟩
    have eq : b=i := Fin.ext (by change i.val-1+1=i.val; omega)
    have h : p.val b=q.val b := (consecutive (i.val-1) before).2
    simpa only [eq] using h

def maxMass (n bits : Nat) : Nat := n*(2^bits-1)

theorem tour_bound (g : WeightedTours.Instance) (p : Permutation g.n) :
    WeightedTours.cost g p≤maxMass g.n g.weightBits := by
  have upper (i : Fin g.n) : g.weight (p.val i) (p.val (next i))≤2^g.weightBits-1 := by
    have fits := g.weightsFit (p.val i) (p.val (next i))
    omega
  have total := FiniteRegions.mass_le_const (List.finRange g.n)
    (fun i => g.weight (p.val i) (p.val (next i))) (2^g.weightBits-1) (fun i _ => upper i)
  simpa only [WeightedTours.cost,maxMass,List.length_finRange,Nat.mul_comm] using total

def fullWeight (n b : Nat) (positive : 0<b) : WeightedTours.Instance where
  n := n
  weight a c := if a=c then 0 else 2^b-1
  budget := 0
  weightBits := b
  budgetBits := 1
  weightBitsPositive := positive
  budgetBitsPositive := by decide
  weightsFit a c := by
    have pos := Nat.two_pow_pos b
    split <;> omega
  budgetFits := by decide
  symmetric a c := by by_cases same : a=c <;> simp [same,eq_comm]
  diagonal a := by simp

theorem full_cost {n : Nat} (large : 3≤n) (bits : Nat) (positive : 0<bits) (p : Permutation n) :
    WeightedTours.cost (fullWeight n bits positive) p=maxMass n bits := by
  unfold WeightedTours.cost maxMass
  have same (i : Fin n) : p.val i≠p.val (next i) := fun h =>
    next_ne (by omega) i ((p.property.1 _ _ h).symm)
  rw [FiniteRegions.mass_congr _ _ (fun _ => 2^bits-1) (fun i => by simp [fullWeight,same i])]
  simp [FiniteRegions.mass_const,Nat.mul_comm,fullWeight]

/-- Take the maximum over every declared unsigned weight table at this
    order, with all weights assigned independently of the tour. -/
theorem word_width {n : Nat} (large : 3≤n) (bits : Nat) (positive : 0<bits) (p : Permutation n)
    (width : Nat) (liveWidth : 0<width)
    (covers : ∀ g : WeightedTours.Instance, g.weightBits=bits →
      ∀ w : Permutation g.n, g.n=n → WeightedTours.cost g w<2^width) :
    BinaryWidths.width (maxMass n bits)≤width := by
  have fits := covers (fullWeight n bits positive) rfl p rfl
  rw [full_cost large bits positive p] at fits
  exact BinaryWidths.minimum _ _ liveWidth fits

theorem chosen_width (g : WeightedTours.Instance) (p : Permutation g.n) :
    WeightedTours.cost g p<2^BinaryWidths.width (maxMass g.n g.weightBits) :=
  Nat.lt_of_le_of_lt (tour_bound g p) (BinaryWidths.fits _)

end NPFormal.SortedTourMask
