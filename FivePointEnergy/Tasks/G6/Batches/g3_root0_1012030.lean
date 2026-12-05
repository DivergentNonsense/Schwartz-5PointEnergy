module

public import FivePointEnergy.Tasks.G6.Batches.g3_root0_1012030.Root1012030

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_1012030

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1012030.rootPath]

theorem proof : BatchComparison .g3 initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact ⟨Root1012030.shardRoot, Root1012030.leaf_decoded, Root1012030.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g3_root0_1012030
