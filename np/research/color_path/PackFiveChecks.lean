import PackFive
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TernaryColor.Packed
namespace Five

/- The prefix fixes 6 internal edge choices. Independent kernel
   evaluations keep the peak memory requirement bounded. -/
theorem case0 : sectionOk [] = true := by decide +kernel
theorem case1 : sectionOk [(6,7)] = true := by decide +kernel
theorem case2 : sectionOk [(6,8)] = true := by decide +kernel
theorem case3 : sectionOk [(6,7),(6,8)] = true := by decide +kernel
theorem case4 : sectionOk [(6,9)] = true := by decide +kernel
theorem case5 : sectionOk [(6,7),(6,9)] = true := by decide +kernel
theorem case6 : sectionOk [(6,8),(6,9)] = true := by decide +kernel
theorem case7 : sectionOk [(6,7),(6,8),(6,9)] = true := by decide +kernel
theorem case8 : sectionOk [(6,10)] = true := by decide +kernel
theorem case9 : sectionOk [(6,7),(6,10)] = true := by decide +kernel
theorem case10 : sectionOk [(6,8),(6,10)] = true := by decide +kernel
theorem case11 : sectionOk [(6,7),(6,8),(6,10)] = true := by decide +kernel
theorem case12 : sectionOk [(6,9),(6,10)] = true := by decide +kernel
theorem case13 : sectionOk [(6,7),(6,9),(6,10)] = true := by decide +kernel
theorem case14 : sectionOk [(6,8),(6,9),(6,10)] = true := by decide +kernel
theorem case15 : sectionOk [(6,7),(6,8),(6,9),(6,10)] = true := by decide +kernel
theorem case16 : sectionOk [(7,8)] = true := by decide +kernel
theorem case17 : sectionOk [(6,7),(7,8)] = true := by decide +kernel
theorem case18 : sectionOk [(6,8),(7,8)] = true := by decide +kernel
theorem case19 : sectionOk [(6,7),(6,8),(7,8)] = true := by decide +kernel
theorem case20 : sectionOk [(6,9),(7,8)] = true := by decide +kernel
theorem case21 : sectionOk [(6,7),(6,9),(7,8)] = true := by decide +kernel
theorem case22 : sectionOk [(6,8),(6,9),(7,8)] = true := by decide +kernel
theorem case23 : sectionOk [(6,7),(6,8),(6,9),(7,8)] = true := by decide +kernel
theorem case24 : sectionOk [(6,10),(7,8)] = true := by decide +kernel
theorem case25 : sectionOk [(6,7),(6,10),(7,8)] = true := by decide +kernel
theorem case26 : sectionOk [(6,8),(6,10),(7,8)] = true := by decide +kernel
theorem case27 : sectionOk [(6,7),(6,8),(6,10),(7,8)] = true := by decide +kernel
theorem case28 : sectionOk [(6,9),(6,10),(7,8)] = true := by decide +kernel
theorem case29 : sectionOk [(6,7),(6,9),(6,10),(7,8)] = true := by decide +kernel
theorem case30 : sectionOk [(6,8),(6,9),(6,10),(7,8)] = true := by decide +kernel
theorem case31 : sectionOk [(6,7),(6,8),(6,9),(6,10),(7,8)] = true := by decide +kernel
theorem case32 : sectionOk [(7,9)] = true := by decide +kernel
theorem case33 : sectionOk [(6,7),(7,9)] = true := by decide +kernel
theorem case34 : sectionOk [(6,8),(7,9)] = true := by decide +kernel
theorem case35 : sectionOk [(6,7),(6,8),(7,9)] = true := by decide +kernel
theorem case36 : sectionOk [(6,9),(7,9)] = true := by decide +kernel
theorem case37 : sectionOk [(6,7),(6,9),(7,9)] = true := by decide +kernel
theorem case38 : sectionOk [(6,8),(6,9),(7,9)] = true := by decide +kernel
theorem case39 : sectionOk [(6,7),(6,8),(6,9),(7,9)] = true := by decide +kernel
theorem case40 : sectionOk [(6,10),(7,9)] = true := by decide +kernel
theorem case41 : sectionOk [(6,7),(6,10),(7,9)] = true := by decide +kernel
theorem case42 : sectionOk [(6,8),(6,10),(7,9)] = true := by decide +kernel
theorem case43 : sectionOk [(6,7),(6,8),(6,10),(7,9)] = true := by decide +kernel
theorem case44 : sectionOk [(6,9),(6,10),(7,9)] = true := by decide +kernel
theorem case45 : sectionOk [(6,7),(6,9),(6,10),(7,9)] = true := by decide +kernel
theorem case46 : sectionOk [(6,8),(6,9),(6,10),(7,9)] = true := by decide +kernel
theorem case47 : sectionOk [(6,7),(6,8),(6,9),(6,10),(7,9)] = true := by decide +kernel
theorem case48 : sectionOk [(7,8),(7,9)] = true := by decide +kernel
theorem case49 : sectionOk [(6,7),(7,8),(7,9)] = true := by decide +kernel
theorem case50 : sectionOk [(6,8),(7,8),(7,9)] = true := by decide +kernel
theorem case51 : sectionOk [(6,7),(6,8),(7,8),(7,9)] = true := by decide +kernel
theorem case52 : sectionOk [(6,9),(7,8),(7,9)] = true := by decide +kernel
theorem case53 : sectionOk [(6,7),(6,9),(7,8),(7,9)] = true := by decide +kernel
theorem case54 : sectionOk [(6,8),(6,9),(7,8),(7,9)] = true := by decide +kernel
theorem case55 : sectionOk [(6,7),(6,8),(6,9),(7,8),(7,9)] = true := by decide +kernel
theorem case56 : sectionOk [(6,10),(7,8),(7,9)] = true := by decide +kernel
theorem case57 : sectionOk [(6,7),(6,10),(7,8),(7,9)] = true := by decide +kernel
theorem case58 : sectionOk [(6,8),(6,10),(7,8),(7,9)] = true := by decide +kernel
theorem case59 : sectionOk [(6,7),(6,8),(6,10),(7,8),(7,9)] = true := by decide +kernel
theorem case60 : sectionOk [(6,9),(6,10),(7,8),(7,9)] = true := by decide +kernel
theorem case61 : sectionOk [(6,7),(6,9),(6,10),(7,8),(7,9)] = true := by decide +kernel
theorem case62 : sectionOk [(6,8),(6,9),(6,10),(7,8),(7,9)] = true := by decide +kernel
theorem case63 : sectionOk [(6,7),(6,8),(6,9),(6,10),(7,8),(7,9)] = true := by decide +kernel

theorem frontOk : (subsets front).all sectionOk = true := by
  simp [front,subsets,
    case0,case1,case2,case3,case4,case5,case6,case7,
    case8,case9,case10,case11,case12,case13,case14,case15,
    case16,case17,case18,case19,case20,case21,case22,case23,
    case24,case25,case26,case27,case28,case29,case30,case31,
    case32,case33,case34,case35,case36,case37,case38,case39,
    case40,case41,case42,case43,case44,case45,case46,case47,
    case48,case49,case50,case51,case52,case53,case54,case55,
    case56,case57,case58,case59,case60,case61,case62,case63]

end Five
end TernaryColor.Packed
