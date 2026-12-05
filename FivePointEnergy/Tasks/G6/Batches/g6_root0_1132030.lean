module

public import FivePointEnergy.Tasks.G6.Batches.g6_root0_1132030.Root1132030
public import FivePointEnergy.Tasks.G6.Batches.g6_root0_1132030.Root1133130

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g6_root0_1132030

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1132030.rootPath, Root1133130.rootPath]

theorem proof : BatchComparison .g6 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨Root1132030.shardRoot, Root1132030.leaf_decoded, Root1132030.rootComparison⟩
  · exact ⟨Root1133130.shardRoot, Root1133130.leaf_decoded, Root1133130.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g6_root0_1132030
