module

public import FivePointEnergy.TaskStatements.G2
import FivePointEnergy.Tasks.G0.Task_G0_4.Auxiliary
import FivePointEnergy.Tasks.G2.Task_G2_2
import FivePointEnergy.Tasks.G2.Task_G2_3
import FivePointEnergy.Tasks.G2.Task_G2_5.Conditional
import FivePointEnergy.Tasks.G2.Task_G2_5.Quadratic
import Mathlib.Tactic.Linarith

namespace FivePointEnergy.Tasks.G2.Task_G2_5

open FivePointEnergy.Contracts FivePointEnergy.TaskStatements.G2

/-- Strict local comparison for all six auxiliary potentials on the deleted centre cube. -/
public theorem proof : G2_5 := by
  have h₂ := Task_G2_2.proof
  have h₃ := Task_G2_3.proof
  intro a
  cases a with
  | g4 => exact Conditional.localStrict_g4 h₂ h₃
  | g5Flat => exact Conditional.localStrict_g5Flat h₂ h₃
  | g5 => exact Conditional.localStrict_g5 h₂ h₃
  | g6 => exact Conditional.localStrict_g6 h₂ h₃
  | g10Sharp => exact Conditional.localStrict_g10Sharp h₂ h₃
  | g10SharpSharp =>
      intro p hp hne
      have hSharp := Conditional.localStrict_g10Sharp h₂ h₃ p hp hne
      have hQuintic := Conditional.localStrict_g5 h₂ h₃ p hp hne
      have hQuadratic := Quadratic.local_le p hp
      unfold avatarEnergy at hSharp hQuintic hQuadratic ⊢
      rw [G0.Task_G0_4.Auxiliary.energy_g10SharpSharp, G0.Task_G0_4.Auxiliary.energy_g10SharpSharp]
      linarith

end FivePointEnergy.Tasks.G2.Task_G2_5
