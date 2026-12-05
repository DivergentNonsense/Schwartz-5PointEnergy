module

public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012032.Root1012032
public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012032.Root1013020
public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012032.Root1013031
public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012032.Root1013123
public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012032.Root1013132

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1012032

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1012032.rootPath, Root1013020.rootPath, Root1013031.rootPath, Root1013123.rootPath, Root1013132.rootPath]

theorem proof : BatchComparison .g3 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨Root1012032.shardRoot, Root1012032.leaf_decoded, Root1012032.rootComparison⟩
  · exact ⟨Root1013020.shardRoot, Root1013020.leaf_decoded, Root1013020.rootComparison⟩
  · exact ⟨Root1013031.shardRoot, Root1013031.leaf_decoded, Root1013031.rootComparison⟩
  · exact ⟨Root1013123.shardRoot, Root1013123.leaf_decoded, Root1013123.rootComparison⟩
  · exact ⟨Root1013132.shardRoot, Root1013132.leaf_decoded, Root1013132.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1012032
