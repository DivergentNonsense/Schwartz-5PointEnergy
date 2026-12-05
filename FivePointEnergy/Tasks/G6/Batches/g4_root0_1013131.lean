module

public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1013131.Root1013131
public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1013131.Root1013132

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_1013131

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1013131.rootPath, Root1013132.rootPath]

theorem proof : BatchComparison .g4 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨Root1013131.shardRoot, Root1013131.leaf_decoded, Root1013131.rootComparison⟩
  · exact ⟨Root1013132.shardRoot, Root1013132.leaf_decoded, Root1013132.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g4_root0_1013131
