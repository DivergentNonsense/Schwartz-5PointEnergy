module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1103031.Root1103031
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1103031.Root1103123
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1103031.Root1103132

namespace FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1103031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Signed quintic comparison on each complete retained root. -/
public theorem proof : BatchComparison .g5Flat initial [[1, 1, 0, 3, 0, 3, 1], [1, 1, 0, 3, 1, 2, 3], [1, 1, 0, 3, 1, 3, 2]] := by
  intro path hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Root1103031.comparison _ (List.mem_singleton_self _)
  · exact Root1103123.comparison _ (List.mem_singleton_self _)
  · exact Root1103132.comparison _ (List.mem_singleton_self _)

end FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1103031
