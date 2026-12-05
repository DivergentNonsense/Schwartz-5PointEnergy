module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012023.Root1012023
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012023.Root1022023
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012023.Root1032020
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012023.Root1032023

namespace FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012023

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Signed quintic comparison on each complete retained root. -/
public theorem proof : BatchComparison .g5Flat initial [[1, 0, 1, 2, 0, 2, 3], [1, 0, 2, 2, 0, 2, 3], [1, 0, 3, 2, 0, 2, 0], [1, 0, 3, 2, 0, 2, 3]] := by
  intro path hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Root1012023.comparison _ (List.mem_singleton_self _)
  · exact Root1022023.comparison _ (List.mem_singleton_self _)
  · exact Root1032020.comparison _ (List.mem_singleton_self _)
  · exact Root1032023.comparison _ (List.mem_singleton_self _)

end FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1012023
