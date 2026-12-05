module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.Data

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Strict comparison on the complete retained root, including its closed faces. -/
public theorem proof : BatchComparison .g4 initial [[0, 0, 2, 2, 0, 2, 0]] := by
  intro path hp
  have h : path = rootPath := List.mem_singleton.mp hp
  subst path
  exact ⟨shardRoot, leaf_decoded, rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020
