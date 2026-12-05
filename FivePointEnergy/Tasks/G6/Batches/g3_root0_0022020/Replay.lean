module

public import FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.Replay
import FivePointEnergy.Tasks.G6.Task_G6_2
import FivePointEnergy.Tasks.G5.Task_G5_3

/-! The cubic certificate uses the same root and point-pair intervals as the quartic batch. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g3_root0_0022020

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval (checkPotential soundPotential)

/-- Opcode 9 uses the cubic bound; the other opcodes use the standard region checks. -/
def acceptLeaf (k : ℕ) (b : Block) : Bool :=
  if k = 9 then checkPotential .g3 b
  else packedLeafCheck (fun _ _ => false) .g3 k b

private theorem acceptLeaf_sound (k : ℕ) (b : Block) (h : acceptLeaf k b = true) :
    StrictOnBlock .g3 b := by
  unfold acceptLeaf at h
  split at h
  · exact soundPotential .g3 h
  · exact Task_G6_4.packedLeafCheck_sound Task_G6_2.proof G5.Task_G5_3.proof
      (fun _ _ hk => Bool.false_ne_true hk |>.elim) h

theorem replay_sound (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith acceptLeaf b n words = true) : StrictOnBlock .g3 b :=
  Task_G6_4.replayPacked_sound acceptLeaf_sound n [b] { rest := words }
    h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.Batches.g3_root0_0022020
