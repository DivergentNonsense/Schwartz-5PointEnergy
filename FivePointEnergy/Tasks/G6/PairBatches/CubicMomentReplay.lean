module

public import FivePointEnergy.Tasks.G6.PairBatches.SecondMomentReplay
import all FivePointEnergy.Tasks.G6.PairBatches.SecondMomentReplay
import FivePointEnergy.Tasks.G6.Task_G6_4

/-! Cubic certificates with both the first and the second energy moment. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.CubicMomentReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval (intervals)

def squareTangents : List ℚ := [3/2, 13/8, 7/4, 5/4, 2, 1]

def checkSquare (b : Block) : Bool :=
  let ds := intervals b
  squareTangents.any (SquareMoment.testAt .g3 ds)

/-- In cubic replay opcode 4 also accepts a certified second-moment lower bound. -/
def acceptLeaf (k : ℕ) (b : Block) : Bool :=
  SecondMomentReplay.acceptLeaf .g3 k b || (k == 4 && checkSquare b)

private theorem acceptLeaf_sound {k : ℕ} {b : Block} (h : acceptLeaf k b = true) :
    StrictOnBlock .g3 b := by
  simp only [acceptLeaf, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨_, hs⟩
  · exact SecondMomentReplay.acceptLeaf_sound h
  · obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hs
    exact SquareMoment.soundAt .g3 ht

theorem replay_sound (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith acceptLeaf b n words = true) : StrictOnBlock .g3 b :=
  Task_G6_4.replayPacked_sound (fun _ _ hk => acceptLeaf_sound hk) n [b] { rest := words }
    h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.PairBatches.CubicMomentReplay
