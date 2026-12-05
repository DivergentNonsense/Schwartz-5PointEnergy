module

public import FivePointEnergy.Tasks.G6.Task_G6_3
import FivePointEnergy.Tasks.G6.Task_G6_2.OmegaExclusion
import FivePointEnergy.Tasks.G6.Task_G6_4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! G6-6 shard `g4-root0-0010101`, domain revision 1 (Schwartz v4 §10.2).
The third square component lies below height zero, so Test D excludes this
closed box from Ω*. The production certificate is a single C2-D instruction
(opcode 8).
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Leaves.g4_root0_0010101

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def shardRoot : Block :=
  ![rect 1 0 1 0 0, rect 1 (-1) 0 (-2) (-1),
    rect 1 (-1) 0 (-2) (-1), rect 1 (-1) 0 (-2) (-1)]

theorem leaf_decoded :
    preliminaryPartition.leafBlock initial [0, 0, 1, 0, 1, 0, 1] = some shardRoot := by
  simp [preliminaryPartition, Partition.uniformQuarter, Partition.leafBlock]
  funext i
  fin_cases i <;> norm_num [xyChild, xChild, replace, xHalf, yHalf, initial, shardRoot, rect]

/-- One C2-D instruction, encoded in the low nibble. -/
def certificateWords : List ℕ := [8]

theorem certificate_checked :
    checkPacked Task_G6_3.proof.check .g4 shardRoot 1 certificateWords = true := by
  decide +kernel

theorem replayed : PackedShardReplay .g4 shardRoot :=
  .packed Task_G6_3.proof.sound certificate_checked

private theorem almostAcceptable : AlmostAcceptable shardRoot := by
  decide +kernel

private theorem heightFails : (shardRoot 2).yhi < 0 := by
  decide +kernel

/-- The first Test D alternative supplies a closed conclusion without an energy
lower-bound premise. -/
theorem proof : StrictOnBlock .g4 shardRoot := by
  intro x hx hdomain
  exact (Task_G6_2.OmegaExclusion.omegaExclusion_sound shardRoot x almostAcceptable
    (.inr (.inr (.inr (Or.inl heightFails)))) hx
    (Task_G6_4.domain_subset_omegaStar .g4 hdomain)).elim

end FivePointEnergy.Tasks.G6.Leaves.g4_root0_0010101
