import NPFormal.FiniteCNFSlices
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ProjectedCatalogue
open GadgetSubstitution MajorityClosure TemplateBridge

/-- One explicit surviving negative world closes an unbounded catalogue
search branch. The discovery algorithm need not be trusted. -/
theorem bad_checked (holds : RepresentationChecker.Holds) (worlds boundaries : List Nat)
    (code : Nat → Nat) (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat)
    (todo pool : List Nat) (u : Nat)
    (member : u∈worlds) (bad : wanted (code u)=false)
    (accepted : RepresentationChecker.accepts holds pool u=true) :
    RepresentationChecker.check holds worlds boundaries code wanted required maximum todo pool=true := by
  have obstruct : RepresentationChecker.obstruct holds worlds boundaries code wanted maximum pool=true := by
    apply Bool.or_eq_true_iff.mpr
    exact Or.inl (List.any_eq_true.mpr ⟨u,member,by simp [accepted,bad]⟩)
  cases todo <;> cases pool <;> rw [RepresentationChecker.check,obstruct] <;> rfl

/-- A full ordinary projected decision contract supplies the coded decision
contract used by the complete finite catalogue. No injective-port assumption
or finite upper bound on the number of clauses is introduced. -/
theorem decision_valid {b n : Nat} (relation : (Fin b → Bool) → Prop)
    (rows : Formula (Fin n)) (retain : Fin b → Fin n)
    (code : Nat → Nat) (wanted : Nat → Bool)
    (code_spec : ∀ u, u<2^n → code u=BitCodes.encode b (project retain (world n u)))
    (wanted_bound : ∀ x, wanted x=true → x<2^b)
    (wanted_spec : ∀ source, relation source ↔ wanted (BitCodes.encode b source)=true)
    (correct : ∀ source, relation source ↔ Projected rows retain source) :
    CatalogueBridge.FormulaValid .cnf (List.range (2^n)) code wanted 1 none rows := by
  constructor
  · intro u member accepted
    rw [code_spec u (List.mem_range.mp member)]
    apply (wanted_spec _).mp
    exact (correct _).mpr ⟨world n u,accepted,rfl⟩
  · intro x accepted
    have encoded : BitCodes.encode b (world b x)=x :=
      BitCodes.encode_world b x (wanted_bound x accepted)
    obtain ⟨target,truth,same⟩ := (correct (world b x)).mp
      ((wanted_spec _).mpr (by rw [encoded];exact accepted))
    have nonempty : 0<((RepresentationChecker.fiber (List.range (2^n)) code x).filter
        (fun u => evaluate .cnf rows (world n u))).length := by
      apply List.length_pos_of_mem (a:=BitCodes.encode n target)
      apply List.mem_filter.mpr
      refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (BitCodes.encode_lt n target),?_⟩,?_⟩
      · apply beq_iff_eq.mpr
        rw [code_spec _ (BitCodes.encode_lt n target),BitCodes.decode_encode,same,encoded]
      · simpa only [BitCodes.decode_encode] using truth
    exact ⟨nonempty,fun _ impossible => by cases impossible⟩

/-- The new unused coordinate does not alter the ordinary existential
projection. Its two witnesses are deliberately not identified. -/
theorem free_projected {b n : Nat} (rows : Formula (Fin n))
    (retain : Fin b → Fin n) (source : Fin b → Bool) :
    Projected (CNFFreeBit.rows rows) (CountedFibers.padRetain retain) source ↔
      Projected rows retain source := by
  constructor
  · rintro ⟨target,accepted,same⟩
    refine ⟨fun i => target i.castSucc,?_,same⟩
    have truth := CNFFreeBit.semantics rows (fun i => target i.castSucc) (target (Fin.last n))
    rw [CountedFibers.restore] at truth
    exact truth ▸ accepted
  · rintro ⟨target,accepted,same⟩
    exact ⟨Fin.lastCases false target,(CNFFreeBit.semantics rows target false).symm ▸ accepted,
      (CountedFibers.pad_project retain target false).trans same⟩

end NPFormal.ProjectedCatalogue
