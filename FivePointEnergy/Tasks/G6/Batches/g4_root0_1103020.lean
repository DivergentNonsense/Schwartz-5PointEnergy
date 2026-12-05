module

public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1103020.Root1103020
public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1103020.Root1103031
public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1103020.Root1103132

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_1103020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1103020.rootPath, Root1103031.rootPath, Root1103132.rootPath]

theorem proof : BatchComparison .g4 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨Root1103020.shardRoot, Root1103020.leaf_decoded, Root1103020.rootComparison⟩
  · exact ⟨Root1103031.shardRoot, Root1103031.leaf_decoded, Root1103031.rootComparison⟩
  · exact ⟨Root1103132.shardRoot, Root1103132.leaf_decoded, Root1103132.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g4_root0_1103020
