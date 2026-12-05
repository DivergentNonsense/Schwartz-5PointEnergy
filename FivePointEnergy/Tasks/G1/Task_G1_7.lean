module

public import FivePointEnergy.TaskStatements.G1
import FivePointEnergy.Tasks.G1.Task_G1_1
import FivePointEnergy.Tasks.G1.Task_G1_7.Certificate
import FivePointEnergy.Tasks.G1.Task_G1_7.Roots

/-! Four simple roots for Schwartz's middle and upper interpolation cases. -/

namespace FivePointEnergy.Tasks.G1.Task_G1_7

open FivePointEnergy.TaskStatements.G1

public theorem proof : G1_7 := by
  intro s hs
  obtain ⟨beta, factor, derivative, zeroSign, fourSign⟩ := Certificate.proof s hs
  exact ⟨beta, factor, derivative, zeroSign, fourSign,
    Roots.of_certificate factor (Task_G1_1.roots_field .middle s) derivative zeroSign fourSign⟩

end FivePointEnergy.Tasks.G1.Task_G1_7
