module

public import FivePointEnergy.Tasks.G6.FrameMoment
public import FivePointEnergy.Tasks.G6.PairBatches.SecondMomentReplay
import all FivePointEnergy.Tasks.G6.PairBatches.SecondMomentReplay
import FivePointEnergy.Tasks.G6.Task_G6_4

/-! Extend the packed comparison replay with a box-dependent second-moment lower bound. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.FrameMomentReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def tangents : List ℚ := [3/2, 13/8, 7/4, 5/4, 2, 1]

def checkSquare (p : PotentialId) (b : Block) : Bool :=
  tangents.any (FrameMoment.squareTestAt p b)

/-- At opcode 4 the frame bound is an additional way to certify the closed leaf. -/
def acceptLeaf (p : PotentialId) (k : ℕ) (b : Block) : Bool :=
  SecondMomentReplay.acceptLeaf p k b || (k == 4 && checkSquare p b)

private theorem acceptLeaf_sound {p : PotentialId} {k : ℕ} {b : Block}
    (h : acceptLeaf p k b = true) : StrictOnBlock p b := by
  simp only [acceptLeaf, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨_, hs⟩
  · exact SecondMomentReplay.acceptLeaf_sound h
  · obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hs
    exact FrameMoment.squareTestAt_sound p ht

theorem replay_sound (p : PotentialId) (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith (acceptLeaf p) b n words = true) : StrictOnBlock p b :=
  Task_G6_4.replayPacked_sound (fun _ _ hk => acceptLeaf_sound hk) n [b] { rest := words }
    h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.PairBatches.FrameMomentReplay
