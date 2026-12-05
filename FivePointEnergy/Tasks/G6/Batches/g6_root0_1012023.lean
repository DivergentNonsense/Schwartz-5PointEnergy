module

public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1012023

namespace FivePointEnergy.Tasks.G6.Batches.g6_root0_1012023

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

public theorem proof : BatchComparison .g6 initial [[1, 0, 1, 2, 0, 2, 3]] :=
  g4_root0_1012023.comparison .g6 (by simp [g4_root0_1012023.potentials])

end FivePointEnergy.Tasks.G6.Batches.g6_root0_1012023
