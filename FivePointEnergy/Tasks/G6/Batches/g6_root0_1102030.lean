module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1102030.Root1102030
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1102030.Root1102032
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1102030.Root1103123
import FivePointEnergy.Tasks.G6.Batches.g6_root0_1102030.Root1103130

namespace FivePointEnergy.Tasks.G6.Batches.g6_root0_1102030

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Sextic comparisons on the retained roots, including the closed cutoff faces. -/
public theorem proof : BatchComparison .g6 initial [[1, 1, 0, 2, 0, 3, 0], [1, 1, 0, 2, 0, 3, 2], [1, 1, 0, 3, 1, 2, 3], [1, 1, 0, 3, 1, 3, 0]] := by
  intro path h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨Root1102030.shardRoot, Root1102030.leaf_decoded, Root1102030.rootComparison⟩
  · exact ⟨Root1102032.shardRoot, Root1102032.leaf_decoded, Root1102032.rootComparison⟩
  · exact ⟨Root1103123.shardRoot, Root1103123.leaf_decoded, Root1103123.rootComparison⟩
  · exact ⟨Root1103130.shardRoot, Root1103130.leaf_decoded, Root1103130.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g6_root0_1102030
