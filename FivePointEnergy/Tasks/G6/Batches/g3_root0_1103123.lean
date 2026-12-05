module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1103123.Root1103123
import FivePointEnergy.Tasks.G6.Batches.g3_root0_1103123.Root1103132

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1103123

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Cubic comparisons for the listed closed B− roots, including their boundaries. -/
public theorem proof : BatchComparison .g3 initial [[1, 1, 0, 3, 1, 2, 3], [1, 1, 0, 3, 1, 3, 2]] := by
  intro path hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨Root1103123.shardRoot, Root1103123.leaf_decoded, Root1103123.rootComparison⟩
  · exact ⟨Root1103132.shardRoot, Root1103132.leaf_decoded, Root1103132.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1103123
