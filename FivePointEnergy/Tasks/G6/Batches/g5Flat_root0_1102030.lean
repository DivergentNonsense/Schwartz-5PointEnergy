module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1102030.Root1102030
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1102030.Root1102032
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1102030.Root1103130

namespace FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1102030

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Signed quintic comparison on each complete retained root. -/
public theorem proof : BatchComparison .g5Flat initial [[1, 1, 0, 2, 0, 3, 0], [1, 1, 0, 2, 0, 3, 2], [1, 1, 0, 3, 1, 3, 0]] := by
  intro path hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Root1102030.comparison _ (List.mem_singleton_self _)
  · exact Root1102032.comparison _ (List.mem_singleton_self _)
  · exact Root1103130.comparison _ (List.mem_singleton_self _)

end FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1102030
