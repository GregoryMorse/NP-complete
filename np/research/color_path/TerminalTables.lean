import TerminalCutoff
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace TernaryColor

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def fourNodes := [6,7,8,9]
def fiveNodes := 10 :: fourNodes
def decisionEdges : Graph := [(6,7),(6,8),(7,9),(0,6),(3,7),(4,8),(1,8),(5,9),(1,9)]
def exactEdges : Graph := [(6,7),(6,8),(7,9),(0,6),(3,7),(4,8),(1,8),(0,9),(5,9),(4,6),(3,9)]

def reject : Row := (false,false,false)
def flipLast (r : Row) : Row := (r.1,r.2.1,!r.2.2)

theorem fits_three : Fits fourNodes decisionEdges ∧ Fits fourNodes exactEdges ∧
    Fits fiveNodes exactEdges := by
  unfold Fits
  decide +kernel

theorem decision_table :
    rows.map (count fourNodes decisionEdges) = [0,1,1,4,1,2,3,5] := by decide +kernel

theorem exact_table :
    rows.map (count fourNodes exactEdges) = [1,0,1,1,1,1,1,1] := by decide +kernel

theorem third_color (r : Row) :
    count fiveNodes exactEdges r = 3 * count fourNodes exactEdges r := by
  have size := factor fits_three.2.2 (v:=10) (by decide)
    (show degree exactEdges 10 ≤ 1 by decide) r
  exact size

theorem decision_solution : Decision fourNodes decisionEdges reject := by
  have tab := decision_table
  simp only [rows,List.map_cons,List.cons.injEq] at tab
  rintro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [reject,tab.1,tab.2.1,tab.2.2.1,
    tab.2.2.2.1,tab.2.2.2.2.1,tab.2.2.2.2.2.1,tab.2.2.2.2.2.2.1,tab.2.2.2.2.2.2.2.1]

theorem exact_solution : Uniform fourNodes exactEdges (flipLast reject) 1 := by
  have tab := exact_table
  simp only [rows,List.map_cons,List.cons.injEq] at tab
  refine ⟨by decide,?_⟩
  rintro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [reject,flipLast,tab.1,tab.2.1,tab.2.2.1,
    tab.2.2.2.1,tab.2.2.2.2.1,tab.2.2.2.2.2.1,tab.2.2.2.2.2.2.1,tab.2.2.2.2.2.2.2.1]

theorem strict_solution : Uniform fiveNodes exactEdges (flipLast reject) 3 := by
  refine ⟨by decide,fun r => ?_⟩
  rw [third_color,exact_solution.2]
  split <;> rfl

theorem oriented (r : Row) :
    count fourNodes exactEdges (flipLast r) = (if r=reject then 0 else 1) ∧
    count fiveNodes exactEdges (flipLast r) = (if r=reject then 0 else 3) := by
  have eq : flipLast r = flipLast reject ↔ r=reject := by simp [flipLast,reject,Prod.ext_iff]
  simp [exact_solution.2,strict_solution.2,eq]

theorem nonuniform (bad : Row) (d : Nat) : ¬ Uniform fourNodes decisionEdges bad d := by
  intro u
  have tab := decision_table
  simp only [rows,List.map_cons,List.cons.injEq] at tab
  have a := (u.2 (false,false,true)).symm.trans tab.2.1
  have b := (u.2 (false,true,true)).symm.trans tab.2.2.2.1
  split at a <;> split at b <;> omega

theorem upper :
    (fourNodes.length = 4 ∧ decisionEdges.length = 9 ∧ Decision fourNodes decisionEdges reject) ∧
    (fourNodes.length = 4 ∧ exactEdges.length = 11 ∧ Uniform fourNodes exactEdges (flipLast reject) 1) ∧
    (fiveNodes.length = 5 ∧ exactEdges.length = 11 ∧ Uniform fiveNodes exactEdges (flipLast reject) 3) :=
  ⟨⟨rfl,rfl,decision_solution⟩,⟨rfl,rfl,exact_solution⟩,⟨rfl,rfl,strict_solution⟩⟩

end TernaryColor
