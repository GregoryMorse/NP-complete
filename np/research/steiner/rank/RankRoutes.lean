import RankTag
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace CoverRank
open NPFormal SteinerBridge FiniteRegions

/-- Skip the entire incidence graph whenever a terminal would be isolated. -/
def complete (p : Cover) := ∀ e : Fin p.elements,∃ i : Fin p.rows, p.has i e=true
instance (p : Cover) : Decidable (complete p) := by unfold complete; infer_instance

def dead : Network := net ⟨1,0,fun _ _ => false⟩ 0 0

theorem none {p : Cover} (h : ¬complete p) (x : Source p) : False := by
  apply h
  intro e
  obtain ⟨i,hits⟩ := ((IndexedExactCover.exact_column _).mp (x.property e)).1
  exact ⟨i,(Bool.and_eq_true_iff.mp hits).1⟩

theorem isolated {p : Cover} {c B : Nat} (h : ¬complete p) (w : Trees p c B) : False :=
  h (supported w.property.1.1)

theorem noTree (y : Solutions problem dead) : False := by
  obtain ⟨i,_⟩ := supported (p:=dead.cover) y.property.1.1 ⟨0,by decide⟩
  exact Fin.elim0 i

theorem extendDecision {u d c B : Nat}
    (h : ∀ p : Cover,p.elements=u → rank p=d → complete p →
      (Nonempty (Source p) ↔ Nonempty (Trees p c B))) : Decides u d c B := by
  intro p e r
  by_cases full : complete p
  · exact h p e r full
  exact ⟨fun ⟨x⟩ => (none full x).elim,fun ⟨w⟩ => (isolated full w).elim⟩

theorem extendAccounts {u d c B k q : Nat}
    (h : ∀ p : Cover,p.elements=u → rank p=d → complete p →
      Nonempty (WitnessEquiv (Trees p c B × Fin k) (Source p × Fin q))) :
    Accounts u d c B k q := by
  intro p e r
  by_cases full : complete p
  · exact h p e r full
  exact ⟨⟨fun w => (isolated full w.1).elim,fun x => (none full x.1).elim,
    fun w => (isolated full w.1).elim,fun x => (none full x.1).elim⟩⟩

def guarded (p : Cover) (q : Network) : Network := if complete p then q else dead

def solve : DecisionReduction IndexedExactCover.problem problem where
  map p := guarded p (cheap p)
  correct p := by
    unfold guarded
    split
    · exact decision.correct p
    · next h => exact ⟨fun ⟨x⟩ => (none h x).elim,fun ⟨y⟩ => (noTree y).elim⟩

def exactPath : ParsimoniousReduction IndexedExactCover.problem problem where
  map p := guarded p (image p (rank p))
  witnesses p := by
    unfold guarded
    split
    · exact exactReduction.witnesses p
    · next h => exact ⟨fun x => (none h x).elim,fun y => (noTree y).elim,
        fun x => (none h x).elim,fun y => (noTree y).elim⟩

def twice : UniformReduction IndexedExactCover.problem problem where
  map p := guarded p (image (pad p) (rank (pad p)))
  factor _ := 2
  positive _ := by decide
  witnesses p := by
    unfold guarded
    split
    · exact doubled.witnesses p
    · next h => exact ⟨fun y => (noTree y).elim,fun x => (none h x.1).elim,
        fun y => (noTree y).elim,fun x => (none h x.1).elim⟩

variable {S : Problem} (before : ParsimoniousReduction S IndexedExactCover.problem) (p : S.Instance)
def through := before.toUniform.trans twice

theorem decisionPath : Nonempty (Solutions S p) ↔ Nonempty (Solutions problem (solve.map (before.map p))) :=
  (before.preserves_decision p).trans (solve.correct _)

theorem exactCount (a : Enumeration (Solutions S p))
    [BEq (Solutions problem ((before.trans exactPath).map p))]
    [LawfulBEq (Solutions problem ((before.trans exactPath).map p))]
    (b : Enumeration (Solutions problem ((before.trans exactPath).map p))) :
    a.values.length=b.values.length :=
  witness_count_eq ((before.trans exactPath).witnesses p) a b

theorem twiceCount [BEq (Solutions S p)] [LawfulBEq (Solutions S p)]
    (a : Enumeration (Solutions S p)) (b : Enumeration (Solutions problem ((through before).map p))) :
    b.values.length=a.values.length*2 ∧ b.values.length/2=a.values.length :=
  ⟨uniform_count_eq ((through before).witnesses p) a b,
   uniform_count_recover ((through before).witnesses p) ((through before).positive p) a b⟩

end CoverRank
