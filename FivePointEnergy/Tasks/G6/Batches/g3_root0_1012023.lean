module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012023.Root1012023
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012023.Root1032020
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012023.Root1032023
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012023.Root1102030
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012023.Root1102032
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012023.Root1103130

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1012023

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Cubic comparisons for the listed closed B− roots, including their boundaries. -/
public theorem proof : BatchComparison .g3 initial [[1, 0, 1, 2, 0, 2, 3], [1, 0, 3, 2, 0, 2, 0], [1, 0, 3, 2, 0, 2, 3], [1, 1, 0, 2, 0, 3, 0], [1, 1, 0, 2, 0, 3, 2], [1, 1, 0, 3, 1, 3, 0]] := by
  intro path hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Root1012023.shardRoot, Root1012023.leaf_decoded, Root1012023.rootComparison⟩
  · exact ⟨Root1032020.shardRoot, Root1032020.leaf_decoded, Root1032020.rootComparison⟩
  · exact ⟨Root1032023.shardRoot, Root1032023.leaf_decoded, Root1032023.rootComparison⟩
  · exact ⟨Root1102030.shardRoot, Root1102030.leaf_decoded, Root1102030.rootComparison⟩
  · exact ⟨Root1102032.shardRoot, Root1102032.leaf_decoded, Root1102032.rootComparison⟩
  · exact ⟨Root1103130.shardRoot, Root1103130.leaf_decoded, Root1103130.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1012023
