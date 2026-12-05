module

public import FivePointEnergy.Tasks.G6.Task_G6_3
import FivePointEnergy.Tasks.G6.Task_G6_2.Upsilon
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Registered G6-10 shard: `g10SharpSharp-root0-1000000` (domain revision 1).
The segment of this box is strictly to the right of the competing region, so the
certificate consists of one C3♯♯ leaf and needs no geometric energy estimate. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Leaves.g10SharpSharp_root0_1000000

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def shardRoot : Block :=
  ![rect 1 1 2 0 0, rect 1 (-2) (-1) (-2) (-1),
    rect 1 (-2) (-1) (-2) (-1), rect 1 (-2) (-1) (-2) (-1)]

theorem leaf_decoded :
    preliminaryPartition.leafBlock initial [1, 0, 0, 0, 0, 0, 0] = some shardRoot := by
  simp [preliminaryPartition, Partition.uniformQuarter, Partition.leafBlock]
  funext i
  fin_cases i <;> norm_num [xyChild, xChild, replace, xHalf, yHalf, initial, shardRoot, rect]

/-- One instruction, with the C3♯♯ opcode in the first nibble. -/
def certificateWords : List ℕ := [10]

theorem certificate_checked :
    checkPacked Task_G6_3.proof.check .g10SharpSharp shardRoot 1 certificateWords = true := by
  decide +kernel

theorem replayed : PackedShardReplay .g10SharpSharp shardRoot :=
  .packed Task_G6_3.proof.sound certificate_checked

theorem outside_competing_region : outsideSpecialBox shardRoot := by
  decide +kernel

theorem proof : StrictOnBlock .g10SharpSharp shardRoot := by
  intro x hx hdomain
  exact (Task_G6_2.Upsilon.upsilonExclusion_sound shardRoot x outside_competing_region hx hdomain).elim

end FivePointEnergy.Tasks.G6.Leaves.g10SharpSharp_root0_1000000
