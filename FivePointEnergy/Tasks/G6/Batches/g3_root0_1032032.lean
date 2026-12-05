module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1032032.Root1032032
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1032032.Root1033123
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1032032.Root1033132

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1032032

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Cubic comparisons for the listed closed B− roots, including their boundaries. -/
public theorem proof : BatchComparison .g3 initial [[1, 0, 3, 2, 0, 3, 2], [1, 0, 3, 3, 1, 2, 3], [1, 0, 3, 3, 1, 3, 2]] := by
  intro path hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨Root1032032.shardRoot, Root1032032.leaf_decoded, Root1032032.rootComparison⟩
  · exact ⟨Root1033123.shardRoot, Root1033123.leaf_decoded, Root1033123.rootComparison⟩
  · exact ⟨Root1033132.shardRoot, Root1033132.leaf_decoded, Root1033132.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1032032
