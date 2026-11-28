import NPFormal.Representation.OrExactOneH2.Leaf0_0
import NPFormal.Representation.OrExactOneH2.Leaf0_1
import NPFormal.Representation.OrExactOneH2.Leaf0_2
import NPFormal.Representation.OrExactOneH2.Leaf0_3
import NPFormal.Representation.OrExactOneH2.Leaf1_0
import NPFormal.Representation.OrExactOneH2.Leaf1_1
import NPFormal.Representation.OrExactOneH2.Leaf1_2
import NPFormal.Representation.OrExactOneH2.Leaf1_3
import NPFormal.Representation.OrExactOneH2.Leaf2_0
import NPFormal.Representation.OrExactOneH2.Leaf2_1
import NPFormal.Representation.OrExactOneH2.Leaf2_2
import NPFormal.Representation.OrExactOneH2.Leaf2_3
import NPFormal.Representation.OrExactOneH2.Leaf3_0
import NPFormal.Representation.OrExactOneH2.Leaf3_1
import NPFormal.Representation.OrExactOneH2.Leaf3_2
import NPFormal.Representation.OrExactOneH2.Leaf3_3
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.RepresentationExamples
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem orExactOneH2Prefix0 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [5,6,7] ([10,12,14,15,17,26,28,29,31,38,39,41,43,44,49,52,53,55,57,60,62,63,65,68,70,72,73,86,87,89,91,92,97,99,101,104,106,108,109,115,116,121,124,125,128]) = true := by
  apply check_branch
  · decide +kernel
  · intro selected hm
    have values : choose 1 (fiber orExactOneH2Worlds orExactOneH2Project 5) = [[29],[21],[13],[5]] := by decide +kernel
    rw [values] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0 | h1 | h2 | h3
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool0_0) = true
      exact orExactOneH2Leaf0_0
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool0_1) = true
      exact orExactOneH2Leaf0_1
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool0_2) = true
      exact orExactOneH2Leaf0_2
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool0_3) = true
      exact orExactOneH2Leaf0_3
theorem orExactOneH2Prefix1 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [5,6,7] ([10,12,14,16,17,26,28,30,31,38,40,41,46,47,49,52,54,55,57,59,62,64,65,67,70,71,74,86,88,89,94,95,97,100,101,103,106,107,110,118,119,121,123,126,129]) = true := by
  apply check_branch
  · decide +kernel
  · intro selected hm
    have values : choose 1 (fiber orExactOneH2Worlds orExactOneH2Project 5) = [[29],[21],[13],[5]] := by decide +kernel
    rw [values] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0 | h1 | h2 | h3
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool1_0) = true
      exact orExactOneH2Leaf1_0
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool1_1) = true
      exact orExactOneH2Leaf1_1
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool1_2) = true
      exact orExactOneH2Leaf1_2
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool1_3) = true
      exact orExactOneH2Leaf1_3
theorem orExactOneH2Prefix2 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [5,6,7] ([10,12,14,15,18,26,28,29,32,38,39,42,43,45,50,52,53,56,57,60,61,63,66,68,69,71,74,86,87,90,91,93,98,99,102,104,105,107,110,115,117,122,123,126,127]) = true := by
  apply check_branch
  · decide +kernel
  · intro selected hm
    have values : choose 1 (fiber orExactOneH2Worlds orExactOneH2Project 5) = [[29],[21],[13],[5]] := by decide +kernel
    rw [values] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0 | h1 | h2 | h3
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool2_0) = true
      exact orExactOneH2Leaf2_0
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool2_1) = true
      exact orExactOneH2Leaf2_1
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool2_2) = true
      exact orExactOneH2Leaf2_2
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool2_3) = true
      exact orExactOneH2Leaf2_3
theorem orExactOneH2Prefix3 : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [5,6,7] ([10,12,14,16,18,26,28,30,32,38,40,42,46,48,50,52,54,56,57,59,61,64,66,67,69,72,73,86,88,90,94,96,98,100,102,103,105,108,109,118,120,122,124,125,130]) = true := by
  apply check_branch
  · decide +kernel
  · intro selected hm
    have values : choose 1 (fiber orExactOneH2Worlds orExactOneH2Project 5) = [[29],[21],[13],[5]] := by decide +kernel
    rw [values] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0 | h1 | h2 | h3
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool3_0) = true
      exact orExactOneH2Leaf3_0
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool3_1) = true
      exact orExactOneH2Leaf3_1
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool3_2) = true
      exact orExactOneH2Leaf3_2
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [6,7] (orExactOneH2Pool3_3) = true
      exact orExactOneH2Leaf3_3
theorem orExactOneH2Checked : check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [0,5,6,7] (List.range 131) = true := by
  apply check_branch
  · decide +kernel
  · intro selected hm
    have values : choose 1 (fiber orExactOneH2Worlds orExactOneH2Project 0) = [[24],[16],[8],[0]] := by decide +kernel
    rw [values] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0 | h1 | h2 | h3
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [5,6,7] ([10,12,14,15,17,26,28,29,31,38,39,41,43,44,49,52,53,55,57,60,62,63,65,68,70,72,73,86,87,89,91,92,97,99,101,104,106,108,109,115,116,121,124,125,128]) = true
      exact orExactOneH2Prefix0
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [5,6,7] ([10,12,14,16,17,26,28,30,31,38,40,41,46,47,49,52,54,55,57,59,62,64,65,67,70,71,74,86,88,89,94,95,97,100,101,103,106,107,110,118,119,121,123,126,129]) = true
      exact orExactOneH2Prefix1
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [5,6,7] ([10,12,14,15,18,26,28,29,32,38,39,42,43,45,50,52,53,56,57,60,61,63,66,68,69,71,74,86,87,90,91,93,98,99,102,104,105,107,110,115,117,122,123,126,127]) = true
      exact orExactOneH2Prefix2
    · subst selected
      change check orExactOneH2Holds orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none [5,6,7] ([10,12,14,16,18,26,28,30,32,38,40,42,46,48,50,52,54,56,57,59,61,64,66,67,69,72,73,86,88,90,94,96,98,100,102,103,105,108,109,118,120,122,124,125,130]) = true
      exact orExactOneH2Prefix3
open TripleCatalogues
theorem orExactOneH2Infeasible (rows : Formula (Fin 5)) (arity : ∀ row ∈ rows, row.length = 3) :
    ¬ FormulaValid .exactOne orExactOneH2Worlds orExactOneH2Project orExactOneH2Wanted 1 none rows :=
  infeasible .exactOne orExactOneH2Worlds (List.range 8) orExactOneH2Project orExactOneH2Wanted 1 none 131
    ExactOne5Represent orExactOneH2Holds ExactOne5Reflected orExactOneH2Positive orExactOneH2Checked rows arity
end NPFormal.RepresentationExamples
