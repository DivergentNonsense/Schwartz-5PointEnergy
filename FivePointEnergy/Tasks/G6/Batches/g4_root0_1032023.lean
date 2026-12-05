module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g4_root0_1032023.Data

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_1032023

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- G₄ comparison on the complete retained root, including the cutoff face. -/
public theorem proof : BatchComparison .g4 initial [[1, 0, 3, 2, 0, 2, 3]] := comparison

end FivePointEnergy.Tasks.G6.Batches.g4_root0_1032023
