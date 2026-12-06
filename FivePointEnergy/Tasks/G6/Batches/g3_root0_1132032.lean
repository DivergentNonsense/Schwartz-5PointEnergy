module

public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1132032.Root1132032
public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1132032.Root1133130

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1132032

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1132032.rootPath, Root1133130.rootPath]

theorem proof : BatchComparison .g3 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨Root1132032.shardRoot, Root1132032.leaf_decoded, Root1132032.rootComparison⟩
  · exact ⟨Root1133130.shardRoot, Root1133130.leaf_decoded, Root1133130.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1132032
