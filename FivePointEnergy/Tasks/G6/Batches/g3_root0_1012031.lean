module

public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1012031
public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1023023
public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031.Root1023032

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1012031.rootPath, Root1023023.rootPath, Root1023032.rootPath]

theorem proof : BatchComparison .g3 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨Root1012031.shardRoot, Root1012031.leaf_decoded, Root1012031.rootComparison⟩
  · exact ⟨Root1023023.shardRoot, Root1023023.leaf_decoded, Root1023023.rootComparison⟩
  · exact ⟨Root1023032.shardRoot, Root1023032.leaf_decoded, Root1023032.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1012031
