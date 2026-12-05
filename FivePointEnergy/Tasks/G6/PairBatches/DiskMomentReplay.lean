module

public import FivePointEnergy.Tasks.G6.PairBatches.DiskReplay
public import FivePointEnergy.Tasks.G6.PairBatches.OmegaMomentReplay
import all FivePointEnergy.Tasks.G6.PairBatches.SecondMomentReplay

/-! Replay a moment certificate on the tighter disk bounds at an energy leaf. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.DiskMomentReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def acceptLeaf (p : PotentialId) (k : ℕ) (b : Block) : Bool :=
  SecondMomentReplay.acceptLeaf p k b ||
    (k == 4 && (DiskReplay.check p b || FrameMomentReplay.checkSquare p (DiskClip.clip b)))

private theorem sound {p : PotentialId} {k : ℕ} {b : Block} (h : acceptLeaf p k b = true) :
    StrictOnBlock p b := by
  simp only [acceptLeaf, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨_, h⟩
  · exact SecondMomentReplay.acceptLeaf_sound h
  · rcases h with h | h
    · exact DiskReplay.sound h
    · obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
      exact DiskClip.strictOnBlock (FrameMoment.squareTestAt_sound p ht)

theorem replay_sound (p : PotentialId) (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith (acceptLeaf p) b n words = true) : StrictOnBlock p b :=
  Task_G6_4.replayPacked_sound (fun _ _ hk => sound hk) n [b] {rest := words} h b
    (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.PairBatches.DiskMomentReplay
