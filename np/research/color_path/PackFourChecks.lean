import PackFour
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TernaryColor.Packed

/- Each check covers all 28^4 choices of contacts with supplied
   vertices in both orientations. Separate kernel reductions bound
   peak memory. A graph with fewer than two links has an isolated
   private vertex and is handled structurally. -/
theorem t3 : check [(6,7),(6,8)] = true := by decide +kernel
theorem t5 : check [(6,7),(6,9)] = true := by decide +kernel
theorem t6 : check [(6,8),(6,9)] = true := by decide +kernel
theorem t7 : check [(6,7),(6,8),(6,9)] = true := by decide +kernel
theorem t9 : check [(6,7),(7,8)] = true := by decide +kernel
theorem t10 : check [(6,8),(7,8)] = true := by decide +kernel
theorem t11 : check [(6,7),(6,8),(7,8)] = true := by decide +kernel
theorem t12 : check [(6,9),(7,8)] = true := by decide +kernel
theorem t13 : check [(6,7),(6,9),(7,8)] = true := by decide +kernel
theorem t14 : check [(6,8),(6,9),(7,8)] = true := by decide +kernel
theorem t15 : check [(6,7),(6,8),(6,9),(7,8)] = true := by decide +kernel
theorem t17 : check [(6,7),(7,9)] = true := by decide +kernel
theorem t18 : check [(6,8),(7,9)] = true := by decide +kernel
theorem t19 : check [(6,7),(6,8),(7,9)] = true := by decide +kernel
theorem t20 : check [(6,9),(7,9)] = true := by decide +kernel
theorem t21 : check [(6,7),(6,9),(7,9)] = true := by decide +kernel
theorem t22 : check [(6,8),(6,9),(7,9)] = true := by decide +kernel
theorem t23 : check [(6,7),(6,8),(6,9),(7,9)] = true := by decide +kernel
theorem t24 : check [(7,8),(7,9)] = true := by decide +kernel
theorem t25 : check [(6,7),(7,8),(7,9)] = true := by decide +kernel
theorem t26 : check [(6,8),(7,8),(7,9)] = true := by decide +kernel
theorem t27 : check [(6,7),(6,8),(7,8),(7,9)] = true := by decide +kernel
theorem t28 : check [(6,9),(7,8),(7,9)] = true := by decide +kernel
theorem t29 : check [(6,7),(6,9),(7,8),(7,9)] = true := by decide +kernel
theorem t30 : check [(6,8),(6,9),(7,8),(7,9)] = true := by decide +kernel
theorem t31 : check [(6,7),(6,8),(6,9),(7,8),(7,9)] = true := by decide +kernel
theorem t33 : check [(6,7),(8,9)] = true := by decide +kernel
theorem t34 : check [(6,8),(8,9)] = true := by decide +kernel
theorem t35 : check [(6,7),(6,8),(8,9)] = true := by decide +kernel
theorem t36 : check [(6,9),(8,9)] = true := by decide +kernel
theorem t37 : check [(6,7),(6,9),(8,9)] = true := by decide +kernel
theorem t38 : check [(6,8),(6,9),(8,9)] = true := by decide +kernel
theorem t39 : check [(6,7),(6,8),(6,9),(8,9)] = true := by decide +kernel
theorem t40 : check [(7,8),(8,9)] = true := by decide +kernel
theorem t41 : check [(6,7),(7,8),(8,9)] = true := by decide +kernel
theorem t42 : check [(6,8),(7,8),(8,9)] = true := by decide +kernel
theorem t43 : check [(6,7),(6,8),(7,8),(8,9)] = true := by decide +kernel
theorem t44 : check [(6,9),(7,8),(8,9)] = true := by decide +kernel
theorem t45 : check [(6,7),(6,9),(7,8),(8,9)] = true := by decide +kernel
theorem t46 : check [(6,8),(6,9),(7,8),(8,9)] = true := by decide +kernel
theorem t47 : check [(6,7),(6,8),(6,9),(7,8),(8,9)] = true := by decide +kernel
theorem t48 : check [(7,9),(8,9)] = true := by decide +kernel
theorem t49 : check [(6,7),(7,9),(8,9)] = true := by decide +kernel
theorem t50 : check [(6,8),(7,9),(8,9)] = true := by decide +kernel
theorem t51 : check [(6,7),(6,8),(7,9),(8,9)] = true := by decide +kernel
theorem t52 : check [(6,9),(7,9),(8,9)] = true := by decide +kernel
theorem t53 : check [(6,7),(6,9),(7,9),(8,9)] = true := by decide +kernel
theorem t54 : check [(6,8),(6,9),(7,9),(8,9)] = true := by decide +kernel
theorem t55 : check [(6,7),(6,8),(6,9),(7,9),(8,9)] = true := by decide +kernel
theorem t56 : check [(7,8),(7,9),(8,9)] = true := by decide +kernel
theorem t57 : check [(6,7),(7,8),(7,9),(8,9)] = true := by decide +kernel
theorem t58 : check [(6,8),(7,8),(7,9),(8,9)] = true := by decide +kernel
theorem t59 : check [(6,7),(6,8),(7,8),(7,9),(8,9)] = true := by decide +kernel
theorem t60 : check [(6,9),(7,8),(7,9),(8,9)] = true := by decide +kernel
theorem t61 : check [(6,7),(6,9),(7,8),(7,9),(8,9)] = true := by decide +kernel
theorem t62 : check [(6,8),(6,9),(7,8),(7,9),(8,9)] = true := by decide +kernel
theorem t63 : check [(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)] = true := by decide +kernel

theorem verified : ∀ g ∈ subsets pairs, 2 ≤ g.length → check g = true := by
  simp [pairs, subsets, List.forall_mem_cons,
    t3,t5,t6,t7,t9,t10,t11,t12,t13,t14,t15,t17,
    t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,
    t30,t31,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,
    t43,t44,t45,t46,t47,t48,t49,t50,t51,t52,t53,t54,
    t55,t56,t57,t58,t59,t60,t61,t62,t63]

end TernaryColor.Packed
