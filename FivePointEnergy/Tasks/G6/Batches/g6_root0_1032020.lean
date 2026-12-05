module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1032020.Root1032020
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1032020.Root1032023
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1032020.Root1032032
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1032020.Root1033123
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1032020.Root1033132

namespace FivePointEnergy.Tasks.G6.Batches.g6_root0_1032020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Sextic comparisons on the complete retained roots, including the cutoff faces. -/
public theorem proof : BatchComparison .g6 initial [[1, 0, 3, 2, 0, 2, 0], [1, 0, 3, 2, 0, 2, 3], [1, 0, 3, 2, 0, 3, 2], [1, 0, 3, 3, 1, 2, 3], [1, 0, 3, 3, 1, 3, 2]] := by
  intro path h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨Root1032020.shardRoot, Root1032020.leaf_decoded, Root1032020.rootComparison⟩
  · exact ⟨Root1032023.shardRoot, Root1032023.leaf_decoded, Root1032023.rootComparison⟩
  · exact ⟨Root1032032.shardRoot, Root1032032.leaf_decoded, Root1032032.rootComparison⟩
  · exact ⟨Root1033123.shardRoot, Root1033123.leaf_decoded, Root1033123.rootComparison⟩
  · exact ⟨Root1033132.shardRoot, Root1033132.leaf_decoded, Root1033132.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g6_root0_1032020
