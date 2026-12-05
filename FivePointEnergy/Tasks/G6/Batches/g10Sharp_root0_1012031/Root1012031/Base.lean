module

public import FivePointEnergy.Tasks.G6.PairBatches.DiskMomentReplay

/-! Bounded reuse of the checked source partition in g4_root0_1012031. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031.Root1012031

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

def rootPath : List (Fin 4) := [1, 0, 1, 2, 0, 3, 1]

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

abbrev boxAt := PairReplay.subBox (SecondMomentReplay.checkedRoot shardRoot (39 / 32))

end FivePointEnergy.Tasks.G6.Batches.g10Sharp_root0_1012031.Root1012031
