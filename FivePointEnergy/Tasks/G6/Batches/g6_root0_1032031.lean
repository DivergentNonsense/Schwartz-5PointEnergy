module

public import FivePointEnergy.Tasks.G6.Batches.g6_root0_1032031.Root1032031
public import FivePointEnergy.Tasks.G6.Batches.g6_root0_1032031.Root1033120
public import FivePointEnergy.Tasks.G6.Batches.g6_root0_1032031.Root1033131

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g6_root0_1032031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1032031.rootPath, Root1033120.rootPath, Root1033131.rootPath]

theorem proof : BatchComparison .g6 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨Root1032031.shardRoot, Root1032031.leaf_decoded, Root1032031.rootComparison⟩
  · exact ⟨Root1033120.shardRoot, Root1033120.leaf_decoded, Root1033120.rootComparison⟩
  · exact ⟨Root1033131.shardRoot, Root1033131.leaf_decoded, Root1033131.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g6_root0_1032031
