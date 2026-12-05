module

public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1033131.Root1033131

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1033131

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1033131.rootPath]

theorem proof : BatchComparison .g3 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact ⟨Root1033131.shardRoot, Root1033131.leaf_decoded, Root1033131.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1033131
