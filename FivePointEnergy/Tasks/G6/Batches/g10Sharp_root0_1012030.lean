module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.PairBatches.root0_1012030.Data

namespace FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012030

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

/-- Strict comparison on the closed retained root 1012030. -/
public theorem proof : BatchComparison .g10Sharp initial [[1, 0, 1, 2, 0, 3, 0]] :=
  root0_1012030.comparison (by simp [root0_1012030.potentials])

end FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012030
