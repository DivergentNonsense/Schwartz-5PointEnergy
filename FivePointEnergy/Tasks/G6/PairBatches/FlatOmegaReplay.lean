module

public import FivePointEnergy.Tasks.G6.FlatFrameMoment
public import FivePointEnergy.Tasks.G6.PairBatches.OmegaMomentReplay
public import FivePointEnergy.Tasks.G6.RectangularExclusion
import all FivePointEnergy.Tasks.G6.FlatFrameMoment
import all FivePointEnergy.Tasks.G6.PairBatches.OmegaMomentReplay

/-! Replay signed-quintic comparisons on the normalized chart crop. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.FlatOmegaReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

/-- Numerical instructions check the crop. Region exclusions may use either box. -/
def acceptLeaf (k : ℕ) (b : Block) : Bool :=
  let c := OmegaClip.clip b
  if k == 4 || k == 9 || k == 11 then
    (k == 4 && OmegaMomentReplay.empty c) || FlatFrameMoment.acceptLeaf k c
  else if k == 10 then
    FlatFrameMoment.acceptLeaf k b || FlatFrameMoment.acceptLeaf k c
  else
    RectangularExclusion.check k b || RectangularExclusion.check k c

private theorem acceptLeaf_sound (k : ℕ) (b : Block) (h : acceptLeaf k b = true) :
    StrictOnBlock .g5Flat b := by
  unfold acceptLeaf at h
  split at h
  · apply OmegaClip.strictOnBlock
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨_, he⟩ | hc
    · exact OmegaMomentReplay.empty_sound he
    · exact FlatFrameMoment.acceptLeaf_sound k _ hc
  · split at h
    · simp only [Bool.or_eq_true] at h
      rcases h with hb | hc
      · exact FlatFrameMoment.acceptLeaf_sound k b hb
      · exact OmegaClip.strictOnBlock (FlatFrameMoment.acceptLeaf_sound k _ hc)
    · simp only [Bool.or_eq_true] at h
      rcases h with hb | hc
      · exact RectangularExclusion.sound hb
      · exact OmegaClip.strictOnBlock (RectangularExclusion.sound hc)

theorem replay_sound (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith acceptLeaf b n words = true) : StrictOnBlock .g5Flat b :=
  Task_G6_4.replayPacked_sound acceptLeaf_sound n [b] { rest := words }
    h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.PairBatches.FlatOmegaReplay
