module

public import FivePointEnergy.TaskStatements.G1
import FivePointEnergy.Tasks.G1.Task_G1_5.Geometry
import FivePointEnergy.Tasks.G1.Task_G1_5.Stationary
import FivePointEnergy.Tasks.G1.Task_G1_5.Diagonal

/-! Tumanov's reduction of a minimizing configuration to a diagonal equilibrium. -/

namespace FivePointEnergy.Tasks.G1.Task_G1_5

open FivePointEnergy.TaskStatements.G1

public theorem proof : G1_5 := by
  intro X hX
  have hvalid := Geometry.valid_of_minimizer hX
  have hplane := Geometry.noncoplanar_of_minimizer hX
  have hstationary := Stationary.of_minimizer hX
  exact ⟨hvalid, hplane, hstationary, Diagonal.exists_equilibrium X hvalid hplane hstationary⟩

end FivePointEnergy.Tasks.G1.Task_G1_5
