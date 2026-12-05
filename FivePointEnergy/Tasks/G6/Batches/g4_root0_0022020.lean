module

public import FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.Replay
import FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.Data

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Every registered potential uses this one decoded root and the common replay. -/
public theorem comparison (m : Member) : BatchComparison m.potential initial [[0, 0, 2, 2, 0, 2, 0]] := by
  intro path hp
  have h : path = rootPath := List.mem_singleton.mp hp
  subst path
  exact ⟨shardRoot, leaf_decoded, rootComparisons m⟩

public theorem proof : BatchComparison .g4 initial [[0, 0, 2, 2, 0, 2, 0]] :=
  comparison .quartic

end FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020
