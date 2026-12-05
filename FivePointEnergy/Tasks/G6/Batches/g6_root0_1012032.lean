module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012032.Root1012032
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012032.Root1013130
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012032.Root1022020
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1012032.Root1022023

namespace FivePointEnergy.Tasks.G6.Batches.g6_root0_1012032

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Sextic comparisons on the complete retained roots, including the cutoff faces. -/
public theorem proof : BatchComparison .g6 initial [[1, 0, 1, 2, 0, 3, 2], [1, 0, 1, 3, 1, 3, 0], [1, 0, 2, 2, 0, 2, 0], [1, 0, 2, 2, 0, 2, 3]] := by
  intro path h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨Root1012032.shardRoot, Root1012032.leaf_decoded, Root1012032.rootComparison⟩
  · exact ⟨Root1013130.shardRoot, Root1013130.leaf_decoded, Root1013130.rootComparison⟩
  · exact ⟨Root1022020.shardRoot, Root1022020.leaf_decoded, Root1022020.rootComparison⟩
  · exact ⟨Root1022023.shardRoot, Root1022023.leaf_decoded, Root1022023.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g6_root0_1012032
