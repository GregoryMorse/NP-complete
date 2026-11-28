import NPFormal.TripleCatalogues.AnchoredNAE4
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
open TripleCatalogues
abbrev xorNAEH1Holds := AnchoredNAE4Holds
abbrev xorNAEH1Worlds := AnchoredNAE4Worlds
def xorNAEH1Project (u : Nat) : Nat := u % 8
def xorNAEH1Wanted (x : Nat) : Bool := #[true,false,false,true,false,true,true,false][x]?.getD false
def xorNAEH1Positive : List Nat := [0,3,5,6]
theorem xorNAEH1Checked : check xorNAEH1Holds xorNAEH1Worlds (List.range 8) xorNAEH1Project xorNAEH1Wanted 1 none xorNAEH1Positive (List.range 29) = true := by decide +kernel
open TripleCatalogues
theorem xorNAEH1Infeasible (rows : Formula (Fin 4)) (arity : ∀ row ∈ rows, row.length = 3) :
    ¬ FormulaValid .nae xorNAEH1Worlds xorNAEH1Project xorNAEH1Wanted 1 none rows :=
  infeasible .nae xorNAEH1Worlds (List.range 8) xorNAEH1Project xorNAEH1Wanted 1 none 29
    AnchoredNAE4Represent xorNAEH1Holds AnchoredNAE4Reflected xorNAEH1Positive xorNAEH1Checked rows arity
end NPFormal.RepresentationExamples
