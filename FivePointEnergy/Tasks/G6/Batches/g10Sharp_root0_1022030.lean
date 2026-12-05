module

public import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1022030.Root1022030
public import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1022030.Root1022032
public import FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1022030.Root1023130

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1022030

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [Root1022030.rootPath, Root1022032.rootPath, Root1023130.rootPath]

theorem proof : BatchComparison .g10Sharp initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨Root1022030.shardRoot, Root1022030.leaf_decoded, Root1022030.rootComparison⟩
  · exact ⟨Root1022032.shardRoot, Root1022032.leaf_decoded, Root1022032.rootComparison⟩
  · exact ⟨Root1023130.shardRoot, Root1023130.leaf_decoded, Root1023130.rootComparison⟩

end FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1022030
