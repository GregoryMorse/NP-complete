import PathVerifierSizes
import NPFormal.InvolutionNormalization
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PathVerifierDivision
open PermutationMatrix PathCycleSemantics

def reverse {n : Nat} (p : Permutation n) : Permutation n where
  val i := p.val i.rev
  property := by
    constructor
    · intro i j eq
      have h := p.property.1 _ _ eq
      simpa only [Fin.rev_rev] using congrArg Fin.rev h
    · intro v
      obtain ⟨i,point⟩ := p.property.2 v
      exact ⟨i.rev,by simpa only [Fin.rev_rev] using point⟩

theorem reverse_twice {n : Nat} (p : Permutation n) : reverse (reverse p)=p := by
  apply Subtype.ext
  funext i
  simp [reverse]

theorem reverse_steps {n : Nat} {adj : Fin n → Fin n → Bool}
    (symmetric : ∀ i j,adj i j=adj j i) (p : Permutation n) (walk : steps adj p) : steps adj (reverse p) := by
  intro i j next
  have prev : i.rev.val=j.rev.val+1 := by
    rw [Fin.val_rev,Fin.val_rev]
    have := i.isLt
    have := j.isLt
    omega
  simpa only [reverse, symmetric (p.val i.rev) (p.val j.rev)] using walk j.rev i.rev prev

def twin (g : HamiltonianEncoding.Instance) : HamiltonianEncoding.Instance := ⟨g.n,true,g.adjacent⟩

def reversePath (g : HamiltonianEncoding.Instance) (symmetric : ∀ i j,g.adjacent i j=g.adjacent j i)
    (w : Solutions problem (twin g)) : Solutions problem (twin g) :=
  ⟨reverse w.val,reverse_steps symmetric w.val w.property.1,fun impossible => Bool.noConfusion impossible⟩

def canonical {n : Nat} (large : 2≤n) (p : Permutation n) : Prop :=
  (p.val (head n (by omega))).val<(p.val (tail n (by omega))).val

instance {n : Nat} (large : 2≤n) (p : Permutation n) : Decidable (canonical large p) := by
  unfold canonical
  infer_instance

theorem canonical_flip {n : Nat} (large : 2≤n) (p : Permutation n) :
    canonical large (reverse p) ↔ ¬canonical large p := by
  have positive : 0<n := by omega
  let a := head n positive
  let b := tail n positive
  have ab : a.rev=b := Fin.ext (by simp [a,b,head,tail,Fin.val_rev])
  have ba : b.rev=a := by rw [← ab,Fin.rev_rev]
  have different : (p.val a).val≠(p.val b).val := by
    intro eq
    have h := congrArg Fin.val (p.property.1 a b (Fin.ext eq))
    change 0=n-1 at h
    omega
  change (p.val a.rev).val<(p.val b.rev).val ↔ ¬(p.val a).val<(p.val b).val
  rw [ab,ba]
  omega

theorem direction_iff (g : HamiltonianEncoding.Instance) (undirected : g.directed=false) (large : 2≤g.n)
    (p : Permutation g.n) : direction g.directed p ↔ canonical large p := by
  constructor
  · intro order
    exact order undirected (head g.n (by omega)) (tail g.n (by omega)) rfl (by change g.n-1+1=g.n; omega) large
  · intro order _ i j first last _
    have a : i=head g.n (by omega) := Fin.ext first
    have b : tail g.n (by omega)=j := Fin.ext (by change g.n-1=j.val; omega)
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (fun x => (p.val x).val) a))
      (Nat.lt_of_lt_of_le order (Nat.le_of_eq (congrArg (fun x => (p.val x).val) b)))

def canonicalView (g : HamiltonianEncoding.Instance) (undirected : g.directed=false) (large : 2≤g.n) :
    WitnessEquiv {w : Solutions problem (twin g) // canonical large w.val} (Solutions problem g) where
  encode w := ⟨w.val.val,w.val.property.1,(direction_iff g undirected large w.val.val).mpr w.property⟩
  decode w := ⟨⟨w.val,w.property.1,fun impossible => Bool.noConfusion impossible⟩,
    (direction_iff g undirected large w.val).mp w.property.2⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def twoPaths (g : HamiltonianEncoding.Instance) (undirected : g.directed=false)
    (symmetric : ∀ i j,g.adjacent i j=g.adjacent j i) (large : 2≤g.n) :
    WitnessEquiv (Solutions problem (twin g)) (Solutions problem g × Fin 2) := by
  letI : DecidablePred (fun w : Solutions problem (twin g) => canonical large w.val) :=
    fun w => by
      change Decidable (canonical large (w.val : Permutation g.n))
      unfold canonical
      infer_instance
  exact (InvolutionNormalization.witnesses (reversePath g symmetric)
    (fun p => Subtype.ext (reverse_twice p.val)) (fun w => canonical large w.val)
    (fun w => canonical_flip large w.val)).trans
      ((canonicalView g undirected large).product WitnessEquiv.boolFin)

def cnf (g : HamiltonianEncoding.Instance) : CNF :=
  (PathVerifierCNF.sat true).map (PathVerifierRows.freePath.map (twin g))

def strictCodec (g : HamiltonianEncoding.Instance) (undirected : g.directed=false)
    (symmetric : ∀ i j,g.adjacent i j=g.adjacent j i) (large : 2≤g.n) :
    WitnessEquiv (Solutions satProblem (cnf g)) (Solutions problem g × Fin 2) :=
  ((PathVerifierRows.freePath.trans (PathVerifierCNF.sat true)).witnesses (twin g)).symm.trans
    (twoPaths g undirected symmetric large)

def threeCNF (g : HamiltonianEncoding.Instance) : NumericRoutes.threeSatProblem.Instance :=
  TypedCNF.exactPrefix.map (cnf g)

def strictThreeCodec (g : HamiltonianEncoding.Instance) (undirected : g.directed=false)
    (symmetric : ∀ i j,g.adjacent i j=g.adjacent j i) (large : 2≤g.n) :
    WitnessEquiv (Solutions NumericRoutes.threeSatProblem (threeCNF g)) (Solutions problem g × Fin 2) :=
  (TypedCNF.exactPrefix.witnesses (cnf g)).symm.trans (strictCodec g undirected symmetric large)

theorem saved_reversal_rows (g : HamiltonianEncoding.Instance) (undirected : g.directed=false) :
    PathVerifierSizes.binaryRows (PathVerifierRows.freePath.map g) true =
      PathVerifierSizes.binaryRows (PathVerifierRows.freePath.map (twin g)) true+PathVerifierSizes.pairCount g.n := by
  simp only [PathVerifierSizes.binaryRows,PathVerifierSizes.orientationCount,PathVerifierRows.freePath,
    undirected,Bool.false_eq_true,ite_false,twin,ite_true,Nat.add_zero,PathVerifierSizes.descending_count]

end NPFormal.PathVerifierDivision
