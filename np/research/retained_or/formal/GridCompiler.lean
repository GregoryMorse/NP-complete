import GridFormula
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GridCompiler
open GadgetSubstitution ForwardBlocks GridFormula

def packed {n : Nat} (b : Block n) : Formula (Fin (n+b.helpers)) := FiniteCNFSlices.flatten b.rows

def formula {n : Nat} (b : Block n) : CNF := FiniteCNF.formula (n+b.helpers) (packed b)

def allAssignments {n : Nat} (h : Nat) : WitnessEquiv ((Fin n → Bool) × (Fin h → Bool))
    (Sum (Fin n) (Fin h) → Bool) where
  encode a := Sum.elim a.1 a.2
  decode a := (fun i => a (.inl i),fun i => a (.inr i))
  decode_encode _ := rfl
  encode_decode a := by funext v; cases v <;> rfl

def structured {n : Nat} (b : Block n) : WitnessEquiv ((x : Fin n → Bool) × Fibre b x)
    {a : (Fin n → Bool) × (Fin b.helpers → Bool) // evaluate .cnf b.rows (Sum.elim a.1 a.2)=true} where
  encode a := ⟨(a.1,a.2.val),a.2.property⟩
  decode a := ⟨a.val.1,⟨a.val.2,a.property⟩⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def ordinary {n : Nat} (b : Block n) : WitnessEquiv ((x : Fin n → Bool) × Fibre b x)
    (Solutions satProblem (formula b)) :=
  ((structured b).trans ((allAssignments b.helpers).restrict _ _ (fun _ => Iff.rfl))).trans
    ((FiniteCNF.reindexWitnesses (FiniteCNFSlices.variables n b.helpers) b.rows).trans
      (FiniteCNF.formulaWitnesses _ (packed b)))

def signed (f : CNF) : Formula (Fin f.n) := f.clauses.map (List.map (fun l => ⟨l.index,l.positive⟩))

theorem signed_round_trip (f : CNF) : FiniteCNF.formula f.n (signed f)=f := by
  cases f with
  | mk n cs => simp [signed,FiniteCNF.formula,List.map_map,Function.comp_def]

def source (f : CNF) : WitnessEquiv (Source (signed f)) (Solutions satProblem f) := by
  have fit := FiniteCNF.formulaWitnesses f.n (signed f)
  rw [signed_round_trip] at fit
  exact fit

def exactReduction : ParsimoniousReduction satProblem satProblem where
  map f := formula (compiled true (signed f))
  witnesses f := (((source f).symm.trans (exactStructured (signed f))).trans (ordinary _))

def decisionReduction : DecisionReduction satProblem satProblem where
  map f := formula (compiled false (signed f))
  correct f := by
    constructor
    · rintro ⟨w⟩
      let x := (source f).decode w
      exact ⟨(ordinary _).encode ⟨x.val,decisionStructured (signed f) x⟩⟩
    · rintro ⟨w⟩
      let a := (ordinary _).decode w
      exact ⟨(source f).encode ⟨a.1,sound a.1 a.2⟩⟩

abbrev freeTag (n : Nat) : Block n := ⟨1,[]⟩

def tagWitnesses {n : Nat} (a : Fin n → Bool) : WitnessEquiv (Fibre (freeTag n) a) Bool where
  encode w := w.val 0
  decode b := ⟨fun _ => b,rfl⟩
  decode_encode w := by
    apply Subtype.ext
    funext i
    have same : i=0 := Fin.ext (by
      have bound : i.val<1 := i.isLt
      change i.val=0
      omega)
    rw [same]
  encode_decode _ := rfl

def tagged {n : Nat} (b : Block n) := append b (freeTag n)

def taggedWitnesses {n : Nat} (b : Block n) : WitnessEquiv ((x : Fin n → Bool) × Fibre (tagged b) x)
    (((x : Fin n → Bool) × Fibre b x) × Bool) where
  encode w :=
    let p := (appendFibre w.1 b (freeTag n)).decode w.2
    (⟨w.1,p.1⟩,(tagWitnesses w.1).encode p.2)
  decode w := ⟨w.1.1,(appendFibre w.1.1 b (freeTag n)).encode (w.1.2,(tagWitnesses w.1.1).decode w.2)⟩
  decode_encode w := by
    simp only [(tagWitnesses w.1).decode_encode]
    exact congrArg (Sigma.mk w.1) ((appendFibre w.1 b (freeTag n)).encode_decode w.2)
  encode_decode w := by
    simp only [(appendFibre w.1.1 b (freeTag n)).decode_encode,(tagWitnesses w.1.1).encode_decode]

def strictReduction : UniformReduction satProblem satProblem where
  map f := formula (tagged (compiled true (signed f)))
  factor _ := 2
  positive _ := by decide
  witnesses f := ((ordinary _).symm.trans (taggedWitnesses _)).trans
    (((exactStructured (signed f)).symm.trans (source f)).product WitnessEquiv.boolFin)

theorem width_bound {n : Nat} (b : Block n) (three : ClauseCosts.width b.rows≤3) :
    ∀ row∈(formula b).clauses,row.length≤3 := by
  intro row found
  obtain ⟨old,member,rfl⟩ := List.mem_map.mp found
  have bound : ClauseCosts.width (packed b)≤3 := by
    simpa only [packed,FiniteCNFSlices.flatten,ClauseCosts.width_substitute] using three
  calc
    _ = old.length := List.length_map (fun l : Signed (Fin (n+b.helpers)) => (⟨l.var,l.positive⟩ : Literal (n+b.helpers)))
    _ ≤ 3 := (ClauseCosts.width_le _ 3).mp bound old member

theorem target_parameters {n : Nat} (b : Block n) :
    (formula b).n=n+b.helpers ∧ (formula b).clauses.length=b.rows.length ∧
      ((formula b).clauses.map List.length).sum=ClauseCosts.cost id b.rows := by
  have sizes := FiniteCNF.formula_parameters (n+b.helpers) (packed b)
  have preserved := substitution_sizes (fun i => ⟨FiniteCNFSlices.flatVar n b.helpers i,true⟩) b.rows
  exact ⟨sizes.1,sizes.2.1.trans preserved.1,
    sizes.2.2.trans (congrArg List.sum preserved.2)⟩

theorem exact_width (f : CNF) : ∀ c∈(exactReduction.map f).clauses,c.length≤3 :=
  width_bound _ (compiled_parameters (signed f) true).2.2.2

theorem decision_width (f : CNF) : ∀ c∈(decisionReduction.map f).clauses,c.length≤3 :=
  width_bound _ (compiled_parameters (signed f) false).2.2.2

theorem strict_width (f : CNF) : ∀ c∈(strictReduction.map f).clauses,c.length≤3 := by
  apply width_bound
  simp only [tagged,append,ClauseCosts.width_append,ClauseCosts.width_substitute,Nat.max_le]
  exact ⟨(compiled_parameters (signed f) true).2.2.2,by simp [freeTag,ClauseCosts.width]⟩

end NPFormal.GridCompiler
