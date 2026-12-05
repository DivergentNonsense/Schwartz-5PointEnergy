module

public import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031.Root1012031

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1012031.rootPath]

theorem proof : BatchComparison .g10Sharp initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact ⟨Root1012031.shardRoot, Root1012031.leaf_decoded, Root1012031.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031
