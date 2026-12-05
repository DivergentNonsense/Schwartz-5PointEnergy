module

public import FivePointEnergy.Tasks.G6.RectangularExclusion
public import FivePointEnergy.Tasks.G6.DiskClip
public import FivePointEnergy.Tasks.G6.TightMomentReplay
public import FivePointEnergy.Tasks.G6.PairBatches.OmegaMomentReplay
import all FivePointEnergy.Tasks.G6.PairBatches.OmegaMomentReplay
import all FivePointEnergy.Tasks.G6.TightMomentReplay

/-! Replay on the closed normalized disk crop of each leaf. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_0132031.DiskReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open PairBatches TightMomentReplay

def accept (w v : Witness) (k : ℕ) (b : Block) : Bool :=
  let c := DiskClip.clip b
  if k = 5 then RectangularExclusion.check k c
  else (k == 10 && OmegaMomentReplay.empty c) || TightMomentReplay.acceptLeaf .g5Flat w v k c

private theorem sound {w v : Witness} (k : ℕ) (b : Block) (h : accept w v k b = true) :
    StrictOnBlock .g5Flat b := by
  apply DiskClip.strictOnBlock
  unfold accept at h
  split at h
  · exact RectangularExclusion.sound h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨_, he⟩ | hm
  · exact OmegaMomentReplay.empty_sound he
  · exact TightMomentReplay.acceptLeaf_sound hm

theorem replay_sound (w v : Witness) (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith (accept w v) b n words = true) : StrictOnBlock .g5Flat b :=
  Task_G6_4.replayPacked_sound (sound (w := w) (v := v)) n [b] { rest := words }
    h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.Batches.g5Flat_root0_0132031.DiskReplay
