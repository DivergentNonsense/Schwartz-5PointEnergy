module

public import FivePointEnergy.Tasks.G2.Task_G2_3.Checks
public import FivePointEnergy.Tasks.G2.Task_G2_3.TaylorEnergy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The four derivative orders are replayed separately. Within each order the first two
coordinate labels split the sorted words into bounded kernel computations. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G2.Task_G2_3

open FivePointEnergy.TaskStatements.G2

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

local macro "replay_center_bounds" : tactic => `(tactic|
  (
    apply verifyOrder_succ_of_heads
    intro head _
    fin_cases head
    all_goals apply verifyHead_succ_of_prefixes
    all_goals intro next hnext
    all_goals (fin_cases next <;> norm_num at hnext)
    all_goals decide +kernel
  ))

theorem third_checked (a : LocalPotential) :
    verifyOrder taylorEnergyQ a 3 0 1 45893 = true := by
  cases a <;> replay_center_bounds

private theorem fourth_checked (a : LocalPotential) :
    verifyOrder taylorEnergyQ a 4 0 (checkScale 1) 75 = true := by
  cases a <;> replay_center_bounds

private theorem fifth_checked (a : LocalPotential) :
    verifyOrder taylorEnergyQ a 5 0 (checkScale 2) 75 = true := by
  cases a <;> replay_center_bounds

private theorem sixth_checked (a : LocalPotential) :
    verifyOrder taylorEnergyQ a 6 0 (checkScale 3) 75 = true := by
  cases a <;> replay_center_bounds

theorem higher_checked (a : LocalPotential) (j : Fin 3) :
    verifyOrder taylorEnergyQ a (j.val + 4) 0 (checkScale (j.val + 1)) 75 = true := by
  fin_cases j
  · exact fourth_checked a
  · exact fifth_checked a
  · exact sixth_checked a

end FivePointEnergy.Tasks.G2.Task_G2_3
