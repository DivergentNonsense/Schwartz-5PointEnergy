module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1103020.Root1103020

namespace FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1103020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Signed quintic comparison on each complete retained root. -/
public theorem proof : BatchComparison .g5Flat initial [[1, 1, 0, 3, 0, 2, 0]] := by
  intro path hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact Root1103020.comparison _ (List.mem_singleton_self _)

end FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_1103020
