module

public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1013130.Root1013130
public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1013130.Root1022023
public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1013130.Root1133032

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1013130

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1013130.rootPath, Root1022023.rootPath, Root1133032.rootPath]

theorem proof : BatchComparison .g3 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨Root1013130.shardRoot, Root1013130.leaf_decoded, Root1013130.rootComparison⟩
  · exact ⟨Root1022023.shardRoot, Root1022023.leaf_decoded, Root1022023.rootComparison⟩
  · exact ⟨Root1133032.shardRoot, Root1133032.leaf_decoded, Root1133032.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1013130
