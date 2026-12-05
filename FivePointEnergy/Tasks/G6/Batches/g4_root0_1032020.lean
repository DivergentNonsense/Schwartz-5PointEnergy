module

public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1032020.Root1032020
public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1032020.Root1032031
public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1032020.Root1032032

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_1032020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1032020.rootPath, Root1032031.rootPath, Root1032032.rootPath]

theorem proof : BatchComparison .g4 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨Root1032020.shardRoot, Root1032020.leaf_decoded, Root1032020.rootComparison⟩
  · exact ⟨Root1032031.shardRoot, Root1032031.leaf_decoded, Root1032031.rootComparison⟩
  · exact ⟨Root1032032.shardRoot, Root1032032.leaf_decoded, Root1032032.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g4_root0_1032020
