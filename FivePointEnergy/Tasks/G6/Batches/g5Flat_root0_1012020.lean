module

public import FivePointEnergy.Tasks.G6.PairBatches.root0_1012020.Data

namespace FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6 FivePointEnergy.Tasks.G6.PairBatches

/-- Strict comparison for `G₅ᵇ` on the complete retained root. -/
public theorem proof : BatchComparison .g5Flat initial [[1, 0, 1, 2, 0, 2, 0]] :=
  root0_1012020.comparison .flatQuintic

end FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012020
