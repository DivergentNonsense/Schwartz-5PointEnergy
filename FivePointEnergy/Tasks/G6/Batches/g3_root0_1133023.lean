module

public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1133023.Root1133023

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1133023

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1133023.rootPath]

theorem proof : BatchComparison .g3 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact ⟨Root1133023.shardRoot, Root1133023.leaf_decoded, Root1133023.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1133023
