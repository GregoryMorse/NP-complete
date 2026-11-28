import NPFormal.TripleCatalogues.AnchoredNAE5
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
open TripleCatalogues
abbrev xorNAEH2Holds := AnchoredNAE5Holds
abbrev xorNAEH2Worlds := AnchoredNAE5Worlds
def xorNAEH2Project (u : Nat) : Nat := u % 8
def xorNAEH2Wanted (x : Nat) : Bool := #[true,false,false,true,false,true,true,false][x]?.getD false
def xorNAEH2Positive : List Nat := [0,3,5,6]
theorem xorNAEH2Checked : check xorNAEH2Holds xorNAEH2Worlds (List.range 8) xorNAEH2Project xorNAEH2Wanted 1 none xorNAEH2Positive (List.range 61) = true := by decide +kernel
open TripleCatalogues
theorem xorNAEH2Infeasible (rows : Formula (Fin 5)) (arity : ∀ row ∈ rows, row.length = 3) :
    ¬ FormulaValid .nae xorNAEH2Worlds xorNAEH2Project xorNAEH2Wanted 1 none rows :=
  infeasible .nae xorNAEH2Worlds (List.range 8) xorNAEH2Project xorNAEH2Wanted 1 none 61
    AnchoredNAE5Represent xorNAEH2Holds AnchoredNAE5Reflected xorNAEH2Positive xorNAEH2Checked rows arity
end NPFormal.RepresentationExamples
