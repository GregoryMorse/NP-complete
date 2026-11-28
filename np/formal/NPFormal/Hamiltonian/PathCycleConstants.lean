import NPFormal.Hamiltonian.PathCycleSemantics
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PathCycleSemantics
open PermutationMatrix HamiltonianMatrix

def identity (n : Nat) : Permutation n := ⟨id,fun _ _ h => h,fun v => ⟨v,rfl⟩⟩

def tinySource (g : HamiltonianEncoding.Instance) (small : g.n≤1) : Solutions problem g :=
  ⟨identity g.n,by
    constructor
    · intro i j step
      have hi := i.isLt
      have hj := j.isLt
      omega
    · intro _ _ _ _ _ large
      omega⟩

theorem tinySource_unique (g : HamiltonianEncoding.Instance) (small : g.n≤1)
    (w : Solutions problem g) : w=tinySource g small := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have hi := i.isLt
  have hj := (w.val.val i).isLt
  apply Fin.ext
  change (w.val.val i).val=i.val
  omega

def constant (directed : Bool) : HamiltonianEncoding.Instance :=
  ⟨minimumOrder directed,directed,fun u v => u != v⟩

theorem constant_large (directed : Bool) :
    (if (constant directed).directed then 2 else 3)≤(constant directed).n := Nat.le_refl _

def tinyCycle (directed : Bool) : Solutions HamiltonianEncoding.problem (constant directed) :=
  ⟨identity (constant directed).n,by
    change HamiltonianEncoding.accepts (constant directed) _
    unfold HamiltonianEncoding.accepts
    rw [dite_eq_left (constant_large directed)]
    have two : 2≤(constant directed).n := by cases directed <;> decide
    refine ⟨rfl,?_,?_⟩
    · intro i
      exact bne_iff_ne.mpr (Ne.symm (next_ne two i))
    · intro h
      change directed=false at h
      subst directed
      change 1<2
      decide⟩

private theorem cycle_eq_identity_two (p : Permutation 2) (root : p.val 0=0) :
    p=identity 2 := by
  apply Subtype.ext
  funext i
  by_cases atRoot : i=0
  · rw [atRoot]
    exact root
  · have nonzero : (p.val i).val≠0 := fun h => atRoot (p.property.1 _ _ ((Fin.ext h).trans root.symm))
    have label := (p.val i).isLt
    have hi := i.isLt
    have iv : i.val≠0 := fun h => atRoot (Fin.ext h)
    apply Fin.ext
    change (p.val i).val=i.val
    omega

private theorem cycle_eq_identity_three (p : Permutation 3) (root : p.val 0=0)
    (ordered : (p.val 1).val<(p.val 2).val) : p=identity 3 := by
  have nonzero (i : Fin 3) (notRoot : i≠0) : 0<(p.val i).val :=
    Nat.pos_of_ne_zero (fun h => notRoot (p.property.1 _ _ ((Fin.ext h).trans root.symm)))
  have one : p.val 1=1 := by
    have u := nonzero 1 (by decide)
    have v := (p.val 2).isLt
    apply Fin.ext
    change (p.val 1).val=1
    omega
  have two : p.val 2=2 := by
    have u := nonzero 1 (by decide)
    have v := (p.val 2).isLt
    apply Fin.ext
    change (p.val 2).val=2
    omega
  apply Subtype.ext
  funext i
  have bound := i.isLt
  have cases : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases cases with hi|hi|hi
  · rw [show i=(0 : Fin 3) from Fin.ext hi]
    exact root
  · rw [show i=(1 : Fin 3) from Fin.ext hi]
    exact one
  · rw [show i=(2 : Fin 3) from Fin.ext hi]
    exact two

theorem tinyCycle_unique (directed : Bool)
    (w : Solutions HamiltonianEncoding.problem (constant directed)) : w=tinyCycle directed := by
  have accepted := w.property
  change HamiltonianEncoding.accepts (constant directed) w.val at accepted
  unfold HamiltonianEncoding.accepts at accepted
  rw [dite_eq_left (constant_large directed)] at accepted
  apply Subtype.ext
  cases directed
  · exact cycle_eq_identity_three w.val accepted.1 (accepted.2.2 rfl)
  · exact cycle_eq_identity_two w.val accepted.1

def tinyWitnesses (g : HamiltonianEncoding.Instance) (small : ¬minimumOrder g.directed≤g.n+1) :
    WitnessEquiv (Solutions problem g) (Solutions HamiltonianEncoding.problem (constant g.directed)) := by
  have sourceSmall : g.n≤1 := by
    unfold minimumOrder at small
    split at small <;> omega
  exact {
    encode _ := tinyCycle g.directed
    decode _ := tinySource g sourceSmall
    decode_encode w := (tinySource_unique g sourceSmall w).symm
    encode_decode w := (tinyCycle_unique g.directed w).symm }

def output (g : HamiltonianEncoding.Instance) : HamiltonianEncoding.Instance :=
  if minimumOrder g.directed≤g.n+1 then universal g else constant g.directed

def reduction : ParsimoniousReduction problem HamiltonianEncoding.problem where
  map := output
  witnesses g := by
    unfold output
    split
    · exact universalWitnesses g (by assumption)
    · exact tinyWitnesses g (by assumption)

theorem count_eq (g : HamiltonianEncoding.Instance)
    [BEq (Solutions problem g)] [LawfulBEq (Solutions problem g)]
    (source : Enumeration (Solutions problem g))
    (target : Enumeration (Solutions HamiltonianEncoding.problem (output g))) :
    target.values.length=source.values.length :=
  witness_count_eq (reduction.witnesses g).symm target source

end NPFormal.PathCycleSemantics
