module

public import FivePointEnergy.Tasks.G6.Batch
import FivePointEnergy.Tasks.G6.Batches.g4_root0_1023130.Root1023130.Data
import FivePointEnergy.Tasks.G6.Batches.g4_root0_1023130.Root1132030.Data

/-! Generated with `scripts/g6/certificate_g4_square_pyramid.py`. -/

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_1023130

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Strict quartic comparison on retained B− roots 1023130 and 1132030. -/
public theorem proof : BatchComparison .g4 initial [[1, 0, 2, 3, 1, 3, 0], [1, 1, 3, 2, 0, 3, 0]] := by
  intro path hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Root1023130.comparison _ (List.mem_singleton_self _)
  · exact Root1132030.comparison _ (List.mem_singleton_self _)

end FivePointEnergy.Tasks.G6.Batches.g4_root0_1023130
