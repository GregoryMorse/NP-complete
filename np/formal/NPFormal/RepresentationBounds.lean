import NPFormal.RepresentationExamples
import NPFormal.BitCodes
set_option linter.unusedSimpArgs false
namespace NPFormal.RepresentationBounds
open GadgetSubstitution CatalogueBridge RepresentationExamples

/-- A declared n-bit world inventory includes unused helpers. -/
def worlds (h : Nat) : List Nat := List.range (2^(3+h))
def anchoredWorlds (h : Nat) : List Nat := (worlds h).filter (fun u => !(u.testBit 3))

theorem or_exactOne_helpers (h : Nat) (rows : Formula (Fin (3+h)))
    (arity : ∀ row ∈ rows, row.length = 3) (required : Nat) (maximum : Option Nat)
    (positive : 0 < required)
    (valid : FormulaValid .exactOne (worlds h) (fun u => u % 8) orExactOneH0Wanted required maximum rows) :
    3 ≤ h := by
  have decision := to_decision .exactOne (worlds h) (fun u => u % 8) orExactOneH0Wanted required maximum positive rows valid
  by_cases hn : 3 ≤ h
  · exact hn
  · have cases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact False.elim (orExactOneH0Infeasible rows arity decision)
    · exact False.elim (orExactOneH1Infeasible rows arity decision)
    · exact False.elim (orExactOneH2Infeasible rows arity decision)

theorem xor_exactOne_helpers (h : Nat) (rows : Formula (Fin (3+h)))
    (arity : ∀ row ∈ rows, row.length = 3) (required : Nat) (maximum : Option Nat)
    (positive : 0 < required)
    (valid : FormulaValid .exactOne (worlds h) (fun u => u % 8) xorExactOneH0Wanted required maximum rows) :
    3 ≤ h := by
  have decision := to_decision .exactOne (worlds h) (fun u => u % 8) xorExactOneH0Wanted required maximum positive rows valid
  by_cases hn : 3 ≤ h
  · exact hn
  · have cases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact False.elim (xorExactOneH0Infeasible rows arity decision)
    · exact False.elim (xorExactOneH1Infeasible rows arity decision)
    · exact False.elim (xorExactOneH2Infeasible rows arity decision)

/-- h includes the reserved false reference; at least two ordinary helpers
are necessary for anchored XOR-to-NAE, for every positive count contract. -/
theorem xor_nae_helpers (h : Nat) (reference : 1 ≤ h) (rows : Formula (Fin (3+h)))
    (arity : ∀ row ∈ rows, row.length = 3) (required : Nat) (maximum : Option Nat)
    (positive : 0 < required)
    (valid : FormulaValid .nae (anchoredWorlds h) (fun u => u % 8) xorNAEH1Wanted required maximum rows) :
    3 ≤ h := by
  have decision := to_decision .nae (anchoredWorlds h) (fun u => u % 8) xorNAEH1Wanted required maximum positive rows valid
  by_cases hn : 3 ≤ h
  · exact hn
  · have cases : h = 1 ∨ h = 2 := by omega
    rcases cases with rfl | rfl
    · exact False.elim (xorNAEH1Infeasible rows arity decision)
    · exact False.elim (xorNAEH2Infeasible rows arity decision)

end NPFormal.RepresentationBounds
