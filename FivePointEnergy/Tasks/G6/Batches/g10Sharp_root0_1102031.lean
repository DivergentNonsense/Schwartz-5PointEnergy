module

public import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1102031.Root1102031
public import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1102031.Root1103020
public import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1102031.Root1103031
public import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1102031.Root1103132

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1102031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1102031.rootPath, Root1103020.rootPath, Root1103031.rootPath, Root1103132.rootPath]

theorem proof : BatchComparison .g10Sharp initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨Root1102031.shardRoot, Root1102031.leaf_decoded, Root1102031.rootComparison⟩
  · exact ⟨Root1103020.shardRoot, Root1103020.leaf_decoded, Root1103020.rootComparison⟩
  · exact ⟨Root1103031.shardRoot, Root1103031.leaf_decoded, Root1103031.rootComparison⟩
  · exact ⟨Root1103132.shardRoot, Root1103132.leaf_decoded, Root1103132.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1102031
