import NPFormal.FullAdder.Bounds6.Leaf0
import NPFormal.FullAdder.Bounds6.Leaf1
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.FullAdder.Bounds6
open GadgetSubstitution TemplateBridge RepresentationChecker
def m9PrefixTrace : WitnessCover.Trace := .branch (fun selected => (if selected == [0] then m9Prefix0Trace else (if selected == [32] then m9Prefix1Trace else (.obstruction 0))))
theorem m9PrefixChecked : WitnessCover.check FullAdder.Catalogue6.holds FullAdder.Catalogue6.weight FullAdder.Catalogue6.worlds FullAdder.Catalogue6.boundaries FullAdder.Catalogue6.project FullAdder.Catalogue6.wanted 1 none 9 27 FullAdder.Catalogue6.positive (List.range 233) m9PrefixTrace = true := by
  unfold m9PrefixTrace
  apply WitnessCover.check_branch
  · decide +kernel
  · intro selected member
    have choices : choose 1 (fiber FullAdder.Catalogue6.worlds FullAdder.Catalogue6.project 0) = [[32],[0]] := by decide +kernel
    rw [choices] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h0 | h1
    · subst selected
      have poolEqual : eligible FullAdder.Catalogue6.holds (List.range 233) [32] = [1,3,5,7,9,12,13,14,15,17,18,19,21,22,23,25,26,27,29,30,32,33,34,35,37,38,39,41,42,43,45,46,48,49,50,51,53,54,55,57,58,60,61,62,63,65,66,68,69,70,72,73,74,75,76,77,78,79,81,82,83,84,85,86,87,89,90,91,92,93,94,95,97,98,99,100,101,102,104,105,106,107,108,109,110,111,113,114,115,116,117,118,119,121,122,123,124,125,126,128,129,130,131,132,133,134,135,137,138,139,140,141,142,144,145,146,147,148,149,150,152,153,154,155,156,157,158,159,161,162,163,164,165,166,167,169,170,171,172,173,174,176,177,178,179,180,181,182,183,185,186,187,188,189,190,192,193,194,195,196,197,198,200,201,202,203,204,205,206,207,209,210,211,212,213,214,216,217,218,219,220,221,222,224,225,226,227,228,229,230,232] := by decide +kernel
      exact Eq.mpr (congrArg (fun ps => WitnessCover.check FullAdder.Catalogue6.holds FullAdder.Catalogue6.weight FullAdder.Catalogue6.worlds FullAdder.Catalogue6.boundaries FullAdder.Catalogue6.project FullAdder.Catalogue6.wanted 1 none 9 27 [9,10,12,19,21,22,31] ps m9Prefix1Trace = true) poolEqual) m9Prefix1Checked
    · subst selected
      have poolEqual : eligible FullAdder.Catalogue6.holds (List.range 233) [0] = [1,3,5,7,9,11,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31,33,34,35,37,38,39,41,42,43,45,46,47,49,50,51,53,54,55,57,58,59,61,62,63,65,66,67,69,70,71,73,74,75,76,77,78,79,81,82,83,84,85,86,87,89,90,91,92,93,94,95,97,98,99,100,101,102,103,105,106,107,108,109,110,111,113,114,115,116,117,118,119,121,122,123,124,125,126,127,129,130,131,132,133,134,135,137,138,139,140,141,142,143,145,146,147,148,149,150,151,153,154,155,156,157,158,159,161,162,163,164,165,166,167,169,170,171,172,173,174,175,177,178,179,180,181,182,183,185,186,187,188,189,190,191,193,194,195,196,197,198,199,201,202,203,204,205,206,207,209,210,211,212,213,214,215,217,218,219,220,221,222,223,225,226,227,228,229,230,231] := by decide +kernel
      exact Eq.mpr (congrArg (fun ps => WitnessCover.check FullAdder.Catalogue6.holds FullAdder.Catalogue6.weight FullAdder.Catalogue6.worlds FullAdder.Catalogue6.boundaries FullAdder.Catalogue6.project FullAdder.Catalogue6.wanted 1 none 9 27 [9,10,12,19,21,22,31] ps m9Prefix0Trace = true) poolEqual) m9Prefix0Checked
def l29PrefixTrace : WitnessCover.Trace := .branch (fun selected => (if selected == [0] then l29Prefix0Trace else (if selected == [32] then l29Prefix1Trace else (.obstruction 0))))
theorem l29PrefixChecked : WitnessCover.check FullAdder.Catalogue6.holds FullAdder.Catalogue6.weight FullAdder.Catalogue6.worlds FullAdder.Catalogue6.boundaries FullAdder.Catalogue6.project FullAdder.Catalogue6.wanted 1 none 29 29 FullAdder.Catalogue6.positive (List.range 233) l29PrefixTrace = true := by
  unfold l29PrefixTrace
  apply WitnessCover.check_branch
  · decide +kernel
  · intro selected member
    have choices : choose 1 (fiber FullAdder.Catalogue6.worlds FullAdder.Catalogue6.project 0) = [[32],[0]] := by decide +kernel
    rw [choices] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h0 | h1
    · subst selected
      have poolEqual : eligible FullAdder.Catalogue6.holds (List.range 233) [32] = [1,3,5,7,9,12,13,14,15,17,18,19,21,22,23,25,26,27,29,30,32,33,34,35,37,38,39,41,42,43,45,46,48,49,50,51,53,54,55,57,58,60,61,62,63,65,66,68,69,70,72,73,74,75,76,77,78,79,81,82,83,84,85,86,87,89,90,91,92,93,94,95,97,98,99,100,101,102,104,105,106,107,108,109,110,111,113,114,115,116,117,118,119,121,122,123,124,125,126,128,129,130,131,132,133,134,135,137,138,139,140,141,142,144,145,146,147,148,149,150,152,153,154,155,156,157,158,159,161,162,163,164,165,166,167,169,170,171,172,173,174,176,177,178,179,180,181,182,183,185,186,187,188,189,190,192,193,194,195,196,197,198,200,201,202,203,204,205,206,207,209,210,211,212,213,214,216,217,218,219,220,221,222,224,225,226,227,228,229,230,232] := by decide +kernel
      exact Eq.mpr (congrArg (fun ps => WitnessCover.check FullAdder.Catalogue6.holds FullAdder.Catalogue6.weight FullAdder.Catalogue6.worlds FullAdder.Catalogue6.boundaries FullAdder.Catalogue6.project FullAdder.Catalogue6.wanted 1 none 29 29 [9,10,12,19,21,22,31] ps l29Prefix1Trace = true) poolEqual) l29Prefix1Checked
    · subst selected
      have poolEqual : eligible FullAdder.Catalogue6.holds (List.range 233) [0] = [1,3,5,7,9,11,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31,33,34,35,37,38,39,41,42,43,45,46,47,49,50,51,53,54,55,57,58,59,61,62,63,65,66,67,69,70,71,73,74,75,76,77,78,79,81,82,83,84,85,86,87,89,90,91,92,93,94,95,97,98,99,100,101,102,103,105,106,107,108,109,110,111,113,114,115,116,117,118,119,121,122,123,124,125,126,127,129,130,131,132,133,134,135,137,138,139,140,141,142,143,145,146,147,148,149,150,151,153,154,155,156,157,158,159,161,162,163,164,165,166,167,169,170,171,172,173,174,175,177,178,179,180,181,182,183,185,186,187,188,189,190,191,193,194,195,196,197,198,199,201,202,203,204,205,206,207,209,210,211,212,213,214,215,217,218,219,220,221,222,223,225,226,227,228,229,230,231] := by decide +kernel
      exact Eq.mpr (congrArg (fun ps => WitnessCover.check FullAdder.Catalogue6.holds FullAdder.Catalogue6.weight FullAdder.Catalogue6.worlds FullAdder.Catalogue6.boundaries FullAdder.Catalogue6.project FullAdder.Catalogue6.wanted 1 none 29 29 [9,10,12,19,21,22,31] ps l29Prefix0Trace = true) poolEqual) l29Prefix0Checked
end NPFormal.FullAdder.Bounds6
