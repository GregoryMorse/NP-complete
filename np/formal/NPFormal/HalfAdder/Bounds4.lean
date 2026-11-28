import NPFormal.HalfAdder.Catalogue4
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.HalfAdder.Bounds4
open GadgetSubstitution TemplateBridge RepresentationChecker
noncomputable def m5Trace : WitnessCover.Trace := (.branch (fun selected => (if selected == [0] then (.branch (fun selected => (if selected == [5] then (.branch (fun selected => (if selected == [6] then (.branch (fun selected => (if selected == [11] then (.cover (.split 39 (.split 36 (.split 38 (.split 33 (.capacity 2) (.split 42 (.capacity 3) (.missing 7))) (.split 60 (.split 33 (.capacity 3) (.split 42 (.capacity 3) (.missing 7))) (.missing 2))) (.split 52 (.split 38 (.split 33 (.capacity 3) (.split 42 (.capacity 3) (.missing 7))) (.split 60 (.capacity 3) (.missing 2))) (.missing 1))) (.missing 4))) else (.obstruction 0)))) else (.obstruction 0)))) else (.obstruction 0)))) else (.obstruction 0))))
theorem m5Checked : WitnessCover.check NPFormal.HalfAdder.Catalogue4.holds NPFormal.HalfAdder.Catalogue4.weight NPFormal.HalfAdder.Catalogue4.worlds
    NPFormal.HalfAdder.Catalogue4.boundaries NPFormal.HalfAdder.Catalogue4.project NPFormal.HalfAdder.Catalogue4.wanted 1 none 5 15
    NPFormal.HalfAdder.Catalogue4.positive (List.range 65) m5Trace = true := by decide +kernel
noncomputable def l15Trace : WitnessCover.Trace := (.branch (fun selected => (if selected == [0] then (.branch (fun selected => (if selected == [5] then (.branch (fun selected => (if selected == [6] then (.branch (fun selected => (if selected == [11] then (.cover (.split 39 (.split 36 (.split 38 (.split 33 (.split 42 (.missing 8) (.split 52 (.missing 8) (.split 60 (.missing 8) (.missing 3)))) (.split 42 (.split 29 (.missing 8) (.split 49 (.missing 8) (.split 57 (.missing 8) (.missing 15)))) (.missing 7))) (.split 60 (.split 33 (.split 19 (.missing 13) (.split 45 (.missing 8) (.split 55 (.missing 13) (.missing 10)))) (.split 42 (.split 19 (.missing 13) (.split 45 (.missing 8) (.split 55 (.missing 13) (.missing 10)))) (.missing 7))) (.missing 2))) (.split 52 (.split 38 (.split 33 (.split 27 (.missing 14) (.split 43 (.missing 8) (.split 63 (.missing 13) (.missing 9)))) (.split 42 (.split 27 (.missing 14) (.split 43 (.missing 8) (.split 63 (.missing 13) (.missing 9)))) (.missing 7))) (.split 60 (.split 33 (.split 27 (.missing 10) (.split 43 (.missing 8) (.split 63 (.missing 10) (.missing 9)))) (.split 42 (.split 27 (.missing 10) (.split 43 (.missing 8) (.split 63 (.missing 10) (.missing 9)))) (.missing 7))) (.missing 2))) (.missing 1))) (.missing 4))) else (.obstruction 0)))) else (.obstruction 0)))) else (.obstruction 0)))) else (.obstruction 0))))
theorem l15Checked : WitnessCover.check NPFormal.HalfAdder.Catalogue4.holds NPFormal.HalfAdder.Catalogue4.weight NPFormal.HalfAdder.Catalogue4.worlds
    NPFormal.HalfAdder.Catalogue4.boundaries NPFormal.HalfAdder.Catalogue4.project NPFormal.HalfAdder.Catalogue4.wanted 1 none 15 15
    NPFormal.HalfAdder.Catalogue4.positive (List.range 65) l15Trace = true := by decide +kernel
end NPFormal.HalfAdder.Bounds4
