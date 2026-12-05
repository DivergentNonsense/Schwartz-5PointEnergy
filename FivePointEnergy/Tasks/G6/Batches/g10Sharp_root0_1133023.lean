module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1133023.Root1133023
import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1133023.Root1133032

namespace FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1133023

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Sharp-potential comparisons on the retained roots, including the closed cutoff faces. -/
public theorem proof : BatchComparison .g10Sharp initial [[1, 1, 3, 3, 0, 2, 3], [1, 1, 3, 3, 0, 3, 2]] := by
  intro path h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨Root1133023.shardRoot, Root1133023.leaf_decoded, Root1133023.rootComparison⟩
  · exact ⟨Root1133032.shardRoot, Root1133032.leaf_decoded, Root1133032.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1133023
