module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1013123.Root1013123

namespace FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1013123

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Signed quintic comparison on each complete retained root. -/
public theorem proof : BatchComparison .g5Flat initial [[1, 0, 1, 3, 1, 2, 3]] := by
  intro path hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact Root1013123.comparison _ (List.mem_singleton_self _)

end FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1013123
