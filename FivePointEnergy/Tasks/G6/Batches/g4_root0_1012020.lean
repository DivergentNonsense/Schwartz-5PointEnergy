module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.PairBatches.root0_1012020.Data

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_1012020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Strict quartic comparison on the closed retained root 1012020. -/
public theorem proof : BatchComparison .g4 initial [[1, 0, 1, 2, 0, 2, 0]] :=
  FivePointEnergy.Tasks.G6.PairBatches.root0_1012020.comparison .quartic

end FivePointEnergy.Tasks.G6.Batches.g4_root0_1012020
