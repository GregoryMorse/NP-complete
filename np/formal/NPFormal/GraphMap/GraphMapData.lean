import NPFormal.GraphMap.GraphMapBits
import NPFormal.CSP.TableTyping
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphMapData
open GraphMapRelations

structure Instance where
  sources : Nat
  targets : Nat
  directed : Bool
  pattern : Fin sources → Fin sources → Bool
  host : Fin targets → Fin targets → Bool
  pattern_simple : GraphMapBits.Simple directed pattern
  host_simple : GraphMapBits.Simple directed host

def relation (p : Instance) : Pair :=
  ⟨p.sources,p.targets,fun i j => p.pattern i j=true,fun i j => p.host i j=true⟩

def problem (mode : Mode) : Problem where
  Instance := Instance
  Witness p := Fin p.sources → Fin p.targets
  valid p := Valid mode (relation p)

def ofView {p : Pair} (v : GraphMapBits.View p) : Instance :=
  ⟨p.sources,p.targets,v.directed,v.pattern,v.host,v.pattern_simple,v.host_simple⟩

def viewWitnesses (mode : Mode) (p : Pair) (v : GraphMapBits.View p) :
    WitnessEquiv (Solutions (GraphMapRelations.problem mode) p) (Solutions (problem mode) (ofView v)) :=
  (WitnessEquiv.refl (Fin p.sources → Fin p.targets)).restrict _ _ (fun f => by
    change Valid mode p f ↔ Valid mode (relation (ofView v)) f
    simp only [Valid,relation,ofView,v.pattern_spec,v.host_spec])

def exactFinite (mode : Mode) : ParsimoniousReduction CSPCNF.finiteProblem (problem mode) where
  map p := ofView (GraphMapBits.exact p.val.val)
  witnesses p := (TypedGraphMap.finite mode).witnesses p |>.trans
    (viewWitnesses mode _ (GraphMapBits.exact p.val.val))

def exactBinary (mode : Mode) : ParsimoniousReduction CSPCNF.binaryProblem (problem mode) :=
  TableTyping.toFinite.trans (exactFinite mode)

def factorialFinite (mode : Mode) : UniformReduction CSPCNF.finiteProblem (problem mode) where
  map p := ofView (GraphMapBits.counted mode p.val.val p.val.property p.property)
  factor := (CompactGraphMap.finite mode).factor
  positive := (CompactGraphMap.finite mode).positive
  witnesses p :=
    (viewWitnesses mode _ (GraphMapBits.counted mode p.val.val p.val.property p.property)).symm.trans
      ((CompactGraphMap.finite mode).witnesses p)

def factorialBinary (mode : Mode) : UniformReduction CSPCNF.binaryProblem (problem mode) :=
  TableTyping.toFinite.toUniform.trans (factorialFinite mode)

theorem binary_factor (mode : Mode) (p : CSPCNF.binaryProblem.Instance) :
    (factorialBinary mode).factor p=(factorialFinite mode).factor (TableTyping.toFinite.map p) := by
  change 1 * (factorialFinite mode).factor (TableTyping.toFinite.map p) = _
  exact Nat.one_mul _

def allPairs (n : Nat) (rule : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (rule i))

theorem allPairs_iff (n : Nat) (rule : Fin n → Fin n → Bool) :
    allPairs n rule=true ↔ ∀ i j,rule i j=true := by
  simp only [allPairs,List.all_eq_true,List.mem_finRange,true_implies]

theorem implies_iff (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by
  cases a <;> cases b <;> decide

def check (mode : Mode) (p : Instance) (w : Fin p.sources → Fin p.targets) : Bool :=
  allPairs p.sources (fun a b => !p.pattern a b || p.host (w a) (w b)) &&
    (if mode=.homomorphism then true else allPairs p.sources (fun a b => !(w a == w b) || a == b)) &&
    (if mode=.induced then allPairs p.sources (fun a b => !p.host (w a) (w b) || p.pattern a b) else true)

theorem check_iff (mode : Mode) (p : Instance) (w : Fin p.sources → Fin p.targets) :
    check mode p w=true ↔ (problem mode).valid p w := by
  have forward : allPairs p.sources (fun a b => !p.pattern a b || p.host (w a) (w b))=true ↔
      ∀ a b,p.pattern a b=true → p.host (w a) (w b)=true := by
    simp only [allPairs_iff,implies_iff]
  have backward : allPairs p.sources (fun a b => !p.host (w a) (w b) || p.pattern a b)=true ↔
      ∀ a b,p.host (w a) (w b)=true → p.pattern a b=true := by
    simp only [allPairs_iff,implies_iff]
  have injectivity : allPairs p.sources (fun a b => !(w a == w b) || a == b)=true ↔
      ∀ a b,w a=w b → a=b := by
    simp only [allPairs_iff,implies_iff,beq_iff_eq]
  cases mode <;> simp [check,problem,Valid,relation,Bool.and_eq_true,forward,backward,injectivity,and_assoc]

def enumerate (mode : Mode) (p : Instance) : Enumeration (Solutions (problem mode) p) :=
  let all := PrivateBlocks.enumeration p.sources (fun _ => Fin p.targets) (fun _ => finEnumeration p.targets)
  (FiniteModels.filterEnumeration all (check mode p)).map
    ((WitnessEquiv.refl _).restrict _ _ (check_iff mode p))

end NPFormal.GraphMapData
