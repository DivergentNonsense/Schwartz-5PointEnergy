module

public import FivePointEnergy.Tasks.G6.Task_G6_4
import FivePointEnergy.Tasks.G5.Task_G5_3
import FivePointEnergy.Tasks.G6.Task_G6_2

/-! # G6-4: the shard replay with G6-2 and G5-3 closed

The registered G6-4 delivery `Task_G6_4.proof` keeps its two premises, the region rules
`RegionLeafRules` (G6-2) and the Energy Theorem `Contracts.EnergyBlockLowerBound` (G5-3). Both are
now merged, so this module discharges them:

* `replaySound`: the packed replay of every G6-3 implementation is sound;
* `strictOnBlock_of_replay`: every shard replay gives `StrictOnBlock` on its root box.

The theorems live in a separate module so that the shared module `Task_G6_4`, which every leaf
box imports, keeps its interface and import closure. Leaf and aggregation proofs that need the
closed form import this module.
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Task_G6_4

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- The packed replay of every G6-3 implementation is sound. The region rules come from G6-2
and the energy lower bound from G5-3. -/
theorem replaySound :
    ∀ leaf : EnergyLeafImplementation, PackedReplaySound (checkPacked leaf.check) :=
  fun leaf => (proof leaf).sound Task_G6_2.proof G5.Task_G5_3.proof

/-- Every shard replay proves the strict comparison on its root box. -/
theorem strictOnBlock_of_replay {p : PotentialId} {b : Block} (h : PackedShardReplay p b) :
    StrictOnBlock p b :=
  strictOnBlock_of_shardReplay Task_G6_2.proof G5.Task_G5_3.proof h

end FivePointEnergy.Tasks.G6.Task_G6_4
