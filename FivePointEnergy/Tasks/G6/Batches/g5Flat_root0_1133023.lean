module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1133023.Root1133023
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1133023.Root1133032

namespace FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1133023

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Signed quintic comparison on each complete retained root. -/
public theorem proof : BatchComparison .g5Flat initial [[1, 1, 3, 3, 0, 2, 3], [1, 1, 3, 3, 0, 3, 2]] := by
  intro path hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Root1133023.comparison _ (List.mem_singleton_self _)
  · exact Root1133032.comparison _ (List.mem_singleton_self _)

end FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1133023
