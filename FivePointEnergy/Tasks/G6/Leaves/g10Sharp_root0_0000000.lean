module

public import FivePointEnergy.Tasks.G6.Task_G6_3
import FivePointEnergy.Tasks.G6.Task_G6_2.OmegaExclusion
import FivePointEnergy.Tasks.G6.Task_G6_4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! G6-9 shard `g10Sharp-root0-0000000`, domain revision 1 (Schwartz v4 §10.2).
The first component has squared norm at most 1, while at least one square
component has squared norm at least 2. Test B excludes this closed box from Ω*,
hence from the target domain `Ω \ (Ω₀ ∪ Υ)`. The production certificate is a single
C2-B instruction (opcode 6).
-/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Leaves.g10Sharp_root0_0000000

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def shardRoot : Block :=
  ![rect 1 0 1 0 0, rect 1 (-2) (-1) (-2) (-1),
    rect 1 (-2) (-1) (-2) (-1), rect 1 (-2) (-1) (-2) (-1)]

theorem leaf_decoded :
    preliminaryPartition.leafBlock initial [0, 0, 0, 0, 0, 0, 0] = some shardRoot := by
  simp [preliminaryPartition, Partition.uniformQuarter, Partition.leafBlock]
  funext i
  fin_cases i <;> norm_num [xyChild, xChild, replace, xHalf, yHalf, initial, shardRoot, rect]

/-- One C2-B instruction, encoded in the low nibble. -/
def certificateWords : List ℕ := [6]

theorem certificate_checked :
    checkPacked Task_G6_3.proof.check .g10Sharp shardRoot 1 certificateWords = true := by
  decide +kernel

theorem replayed : PackedShardReplay .g10Sharp shardRoot :=
  .packed Task_G6_3.proof.sound certificate_checked

private theorem almostAcceptable : AlmostAcceptable shardRoot := by
  decide +kernel

private theorem normOrderFails :
    ∃ j : Fin 3, maxNormSq (shardRoot 0) < minNormSq (shardRoot j.succ) := by
  decide +kernel

/-- Test B supplies a closed conclusion without an energy lower-bound premise. -/
theorem proof : StrictOnBlock .g10Sharp shardRoot := by
  intro x hx hdomain
  exact (Task_G6_2.OmegaExclusion.omegaExclusion_sound shardRoot x almostAcceptable
    (.inr (.inl normOrderFails)) hx
    (Task_G6_4.domain_subset_omegaStar .g10Sharp hdomain)).elim

end FivePointEnergy.Tasks.G6.Leaves.g10Sharp_root0_0000000
