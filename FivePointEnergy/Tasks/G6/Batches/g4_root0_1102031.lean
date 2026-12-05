module

public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1102031.Root1102031
public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1102031.Root1103120
public import FivePointEnergy.Tasks.G6.Batches.g4_root0_1102031.Root1103131

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_1102031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1102031.rootPath, Root1103120.rootPath, Root1103131.rootPath]

theorem proof : BatchComparison .g4 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨Root1102031.shardRoot, Root1102031.leaf_decoded, Root1102031.rootComparison⟩
  · exact ⟨Root1103120.shardRoot, Root1103120.leaf_decoded, Root1103120.rootComparison⟩
  · exact ⟨Root1103131.shardRoot, Root1103131.leaf_decoded, Root1103131.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g4_root0_1102031
