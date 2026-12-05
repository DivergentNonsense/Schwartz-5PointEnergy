module

public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1033120.Root1033120
public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1033120.Root1033131

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_1033120

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1033120.rootPath, Root1033131.rootPath]

theorem proof : BatchComparison .g4 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨Root1033120.shardRoot, Root1033120.leaf_decoded, Root1033120.rootComparison⟩
  · exact ⟨Root1033131.shardRoot, Root1033131.leaf_decoded, Root1033131.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g4_root0_1033120
