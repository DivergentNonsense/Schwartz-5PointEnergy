module

public import FivePointEnergy.Tasks.G6.Batch
public import FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval
import FivePointEnergy.Tasks.G6.Task_G6_2
import FivePointEnergy.Tasks.G5.Task_G5_3

/-! Local preorder replay with a rational tangent test at an energy leaf. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def rootPath : List (Fin 4) := [0, 0, 2, 2, 0, 2, 0]

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

def subBox (path : List (Fin 4 × Fin 4)) : Block :=
  path.foldl (fun b step =>
    if step.1 = 0 then xChild b (step.2 == 1) else
      xyChild b step.1 (step.2 == 1 || step.2 == 2) (step.2 == 2 || step.2 == 3)) shardRoot

/-- In this batch, opcode 9 checks the rational interval tangent bound for `G₄`. -/
def acceptLeaf (k : ℕ) (b : Block) : Bool :=
  if k = 9 then PairInterval.check b
  else packedLeafCheck (fun _ _ => false) .g4 k b

private theorem acceptLeaf_sound (k : ℕ) (b : Block) (h : acceptLeaf k b = true) :
    StrictOnBlock .g4 b := by
  unfold acceptLeaf at h
  split at h
  · exact PairInterval.sound b h
  · exact Task_G6_4.packedLeafCheck_sound Task_G6_2.proof G5.Task_G5_3.proof
      (fun _ _ hk => Bool.false_ne_true hk |>.elim) h

theorem replay_sound (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith acceptLeaf b n words = true) : StrictOnBlock .g4 b :=
  Task_G6_4.replayPacked_sound acceptLeaf_sound n [b] { rest := words }
    h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020
