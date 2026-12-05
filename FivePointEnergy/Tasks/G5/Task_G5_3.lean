module

public import FivePointEnergy.TaskStatements.G5
import FivePointEnergy.TaskStatements.G5Aggregation
import FivePointEnergy.Tasks.G5.Task_G5_1
import FivePointEnergy.Tasks.G5.Task_G5_2

namespace FivePointEnergy.Tasks.G5.Task_G5_3

open FivePointEnergy.TaskStatements.G5

/-- Theorem 8.1, with the hull and directed replacement bounds supplied. -/
public theorem proof : G5_3 :=
  energyBlockLowerBound_of_hull_and_replacement Task_G5_1.proof
    (Task_G5_2.proof Task_G5_1.proof)

end FivePointEnergy.Tasks.G5.Task_G5_3
