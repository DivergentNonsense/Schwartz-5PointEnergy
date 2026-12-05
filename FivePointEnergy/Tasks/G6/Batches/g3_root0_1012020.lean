module

public import FivePointEnergy.Tasks.G6.PairBatches.root0_1012020.Data

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1012020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- The closed B− root is checked by the shared five-potential certificate. -/
public theorem proof : BatchComparison .g3 initial [[1, 0, 1, 2, 0, 2, 0]] :=
  FivePointEnergy.Tasks.G6.PairBatches.root0_1012020.comparison .cubic

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1012020
