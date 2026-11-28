import NPFormal.HalfAdder.Catalogue5
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.HalfAdder.Bounds5
open GadgetSubstitution TemplateBridge RepresentationChecker
noncomputable def m5Trace : WitnessCover.Trace := (.branch (fun selected => (if selected == [0,16] then (.branch (fun selected => (if selected == [5,21] then (.branch (fun selected => (if selected == [6,22] then (.branch (fun selected => (if selected == [11,27] then (.cover (.split 57 (.split 54 (.split 56 (.split 51 (.capacity 4) (.split 60 (.capacity 6) (.missing 7))) (.split 102 (.split 51 (.capacity 6) (.split 60 (.capacity 6) (.missing 7))) (.missing 2))) (.split 78 (.split 56 (.split 51 (.capacity 6) (.split 60 (.capacity 6) (.missing 7))) (.split 102 (.capacity 6) (.missing 2))) (.missing 1))) (.missing 4))) else (.obstruction 0)))) else (.obstruction 0)))) else (.obstruction 0)))) else (.obstruction 0))))
theorem m5Checked : WitnessCover.check NPFormal.HalfAdder.Catalogue5.holds NPFormal.HalfAdder.Catalogue5.weight NPFormal.HalfAdder.Catalogue5.worlds
    NPFormal.HalfAdder.Catalogue5.boundaries NPFormal.HalfAdder.Catalogue5.project NPFormal.HalfAdder.Catalogue5.wanted 2 none 5 15
    NPFormal.HalfAdder.Catalogue5.positive (List.range 131) m5Trace = true := by decide +kernel
noncomputable def l15Trace : WitnessCover.Trace := (.branch (fun selected => (if selected == [0,16] then (.branch (fun selected => (if selected == [5,21] then (.branch (fun selected => (if selected == [6,22] then (.branch (fun selected => (if selected == [11,27] then (.cover (.split 57 (.split 54 (.split 56 (.split 51 (.split 60 (.missing 8) (.split 78 (.missing 8) (.split 102 (.missing 8) (.missing 3)))) (.split 60 (.split 39 (.missing 8) (.split 75 (.missing 8) (.split 99 (.missing 8) (.split 124 (.missing 8) (.missing 15))))) (.missing 7))) (.split 102 (.split 51 (.split 21 (.missing 13) (.split 63 (.missing 8) (.split 81 (.missing 13) (.split 96 (.missing 13) (.missing 10))))) (.split 60 (.split 21 (.missing 13) (.split 63 (.missing 8) (.split 81 (.missing 13) (.split 96 (.missing 13) (.missing 10))))) (.missing 7))) (.missing 2))) (.split 78 (.split 56 (.split 51 (.split 33 (.missing 14) (.split 61 (.missing 8) (.split 105 (.missing 13) (.split 120 (.missing 14) (.missing 9))))) (.split 60 (.split 33 (.missing 14) (.split 61 (.missing 8) (.split 105 (.missing 13) (.split 120 (.missing 14) (.missing 9))))) (.missing 7))) (.split 102 (.split 51 (.split 33 (.missing 10) (.split 61 (.missing 8) (.split 105 (.missing 10) (.split 120 (.missing 10) (.missing 9))))) (.split 60 (.split 33 (.missing 10) (.split 61 (.missing 8) (.split 105 (.missing 10) (.split 120 (.missing 10) (.missing 9))))) (.missing 7))) (.missing 2))) (.missing 1))) (.missing 4))) else (.obstruction 0)))) else (.obstruction 0)))) else (.obstruction 0)))) else (.obstruction 0))))
theorem l15Checked : WitnessCover.check NPFormal.HalfAdder.Catalogue5.holds NPFormal.HalfAdder.Catalogue5.weight NPFormal.HalfAdder.Catalogue5.worlds
    NPFormal.HalfAdder.Catalogue5.boundaries NPFormal.HalfAdder.Catalogue5.project NPFormal.HalfAdder.Catalogue5.wanted 2 none 15 15
    NPFormal.HalfAdder.Catalogue5.positive (List.range 131) l15Trace = true := by decide +kernel
end NPFormal.HalfAdder.Bounds5
