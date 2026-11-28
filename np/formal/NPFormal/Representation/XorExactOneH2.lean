import NPFormal.Representation.XorExactOneH2.Leaf0_0
import NPFormal.Representation.XorExactOneH2.Leaf0_1
import NPFormal.Representation.XorExactOneH2.Leaf0_2
import NPFormal.Representation.XorExactOneH2.Leaf0_3
import NPFormal.Representation.XorExactOneH2.Leaf1_0
import NPFormal.Representation.XorExactOneH2.Leaf1_1
import NPFormal.Representation.XorExactOneH2.Leaf1_2
import NPFormal.Representation.XorExactOneH2.Leaf1_3
import NPFormal.Representation.XorExactOneH2.Leaf2_0
import NPFormal.Representation.XorExactOneH2.Leaf2_1
import NPFormal.Representation.XorExactOneH2.Leaf2_2
import NPFormal.Representation.XorExactOneH2.Leaf2_3
import NPFormal.Representation.XorExactOneH2.Leaf3_0
import NPFormal.Representation.XorExactOneH2.Leaf3_1
import NPFormal.Representation.XorExactOneH2.Leaf3_2
import NPFormal.Representation.XorExactOneH2.Leaf3_3
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem xorExactOneH2Prefix0 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [3,5,6] ([10,12,14,15,17,26,28,29,31,38,39,41,43,44,49,52,53,55,57,60,62,63,65,68,70,72,73,86,87,89,91,92,97,99,101,104,106,108,109,115,116,121,124,125,128]) = true := by
  apply check_branch
  · decide +kernel
  · intro selected hm
    have values : choose 1 (fiber xorExactOneH2Worlds xorExactOneH2Project 3) = [[27],[19],[11],[3]] := by decide +kernel
    rw [values] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0 | h1 | h2 | h3
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool0_0) = true
      exact xorExactOneH2Leaf0_0
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool0_1) = true
      exact xorExactOneH2Leaf0_1
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool0_2) = true
      exact xorExactOneH2Leaf0_2
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool0_3) = true
      exact xorExactOneH2Leaf0_3
theorem xorExactOneH2Prefix1 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [3,5,6] ([10,12,14,16,17,26,28,30,31,38,40,41,46,47,49,52,54,55,57,59,62,64,65,67,70,71,74,86,88,89,94,95,97,100,101,103,106,107,110,118,119,121,123,126,129]) = true := by
  apply check_branch
  · decide +kernel
  · intro selected hm
    have values : choose 1 (fiber xorExactOneH2Worlds xorExactOneH2Project 3) = [[27],[19],[11],[3]] := by decide +kernel
    rw [values] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0 | h1 | h2 | h3
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool1_0) = true
      exact xorExactOneH2Leaf1_0
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool1_1) = true
      exact xorExactOneH2Leaf1_1
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool1_2) = true
      exact xorExactOneH2Leaf1_2
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool1_3) = true
      exact xorExactOneH2Leaf1_3
theorem xorExactOneH2Prefix2 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [3,5,6] ([10,12,14,15,18,26,28,29,32,38,39,42,43,45,50,52,53,56,57,60,61,63,66,68,69,71,74,86,87,90,91,93,98,99,102,104,105,107,110,115,117,122,123,126,127]) = true := by
  apply check_branch
  · decide +kernel
  · intro selected hm
    have values : choose 1 (fiber xorExactOneH2Worlds xorExactOneH2Project 3) = [[27],[19],[11],[3]] := by decide +kernel
    rw [values] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0 | h1 | h2 | h3
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool2_0) = true
      exact xorExactOneH2Leaf2_0
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool2_1) = true
      exact xorExactOneH2Leaf2_1
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool2_2) = true
      exact xorExactOneH2Leaf2_2
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool2_3) = true
      exact xorExactOneH2Leaf2_3
theorem xorExactOneH2Prefix3 : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [3,5,6] ([10,12,14,16,18,26,28,30,32,38,40,42,46,48,50,52,54,56,57,59,61,64,66,67,69,72,73,86,88,90,94,96,98,100,102,103,105,108,109,118,120,122,124,125,130]) = true := by
  apply check_branch
  · decide +kernel
  · intro selected hm
    have values : choose 1 (fiber xorExactOneH2Worlds xorExactOneH2Project 3) = [[27],[19],[11],[3]] := by decide +kernel
    rw [values] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0 | h1 | h2 | h3
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool3_0) = true
      exact xorExactOneH2Leaf3_0
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool3_1) = true
      exact xorExactOneH2Leaf3_1
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool3_2) = true
      exact xorExactOneH2Leaf3_2
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [5,6] (xorExactOneH2Pool3_3) = true
      exact xorExactOneH2Leaf3_3
theorem xorExactOneH2Checked : check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [0,3,5,6] (List.range 131) = true := by
  apply check_branch
  · decide +kernel
  · intro selected hm
    have values : choose 1 (fiber xorExactOneH2Worlds xorExactOneH2Project 0) = [[24],[16],[8],[0]] := by decide +kernel
    rw [values] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0 | h1 | h2 | h3
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [3,5,6] ([10,12,14,15,17,26,28,29,31,38,39,41,43,44,49,52,53,55,57,60,62,63,65,68,70,72,73,86,87,89,91,92,97,99,101,104,106,108,109,115,116,121,124,125,128]) = true
      exact xorExactOneH2Prefix0
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [3,5,6] ([10,12,14,16,17,26,28,30,31,38,40,41,46,47,49,52,54,55,57,59,62,64,65,67,70,71,74,86,88,89,94,95,97,100,101,103,106,107,110,118,119,121,123,126,129]) = true
      exact xorExactOneH2Prefix1
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [3,5,6] ([10,12,14,15,18,26,28,29,32,38,39,42,43,45,50,52,53,56,57,60,61,63,66,68,69,71,74,86,87,90,91,93,98,99,102,104,105,107,110,115,117,122,123,126,127]) = true
      exact xorExactOneH2Prefix2
    · subst selected
      change check xorExactOneH2Holds xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none [3,5,6] ([10,12,14,16,18,26,28,30,32,38,40,42,46,48,50,52,54,56,57,59,61,64,66,67,69,72,73,86,88,90,94,96,98,100,102,103,105,108,109,118,120,122,124,125,130]) = true
      exact xorExactOneH2Prefix3
open TripleCatalogues
theorem xorExactOneH2Infeasible (rows : Formula (Fin 5)) (arity : ∀ row ∈ rows, row.length = 3) :
    ¬ FormulaValid .exactOne xorExactOneH2Worlds xorExactOneH2Project xorExactOneH2Wanted 1 none rows :=
  infeasible .exactOne xorExactOneH2Worlds (List.range 8) xorExactOneH2Project xorExactOneH2Wanted 1 none 131
    ExactOne5Represent xorExactOneH2Holds ExactOne5Reflected xorExactOneH2Positive xorExactOneH2Checked rows arity
end NPFormal.RepresentationExamples
