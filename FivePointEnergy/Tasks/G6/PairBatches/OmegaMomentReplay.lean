module

public import FivePointEnergy.Tasks.G6.OmegaClip
public import FivePointEnergy.Tasks.G6.PairBatches.FrameMomentReplay
import all FivePointEnergy.Tasks.G6.PairBatches.SecondMomentReplay

/-! Replay the interval comparisons after applying the normalized chart constraints. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.OmegaMomentReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020.PairInterval (checkPotential soundPotential)

def empty (b : Block) : Bool :=
  decide (∃ i : Fin 4, (b i).xhi < (b i).xlo ∨ (b i).yhi < (b i).ylo)

private theorem empty_sound {p : PotentialId} {b : Block} (h : empty b = true) :
    StrictOnBlock p b := by
  obtain ⟨i, hi⟩ := of_decide_eq_true h
  intro x hx _
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := hx i
  rcases hi with hi | hi
  · exact False.elim ((Rat.cast_lt.mpr hi).not_ge (hx₀.trans hx₁))
  · exact False.elim ((Rat.cast_lt.mpr hi).not_ge (hy₀.trans hy₁))

def checkClipped (p : PotentialId) (b : Block) : Bool :=
  let c := OmegaClip.clip b
  empty c || checkPotential p c || FrameMomentReplay.checkSquare p c

private theorem checkClipped_sound (p : PotentialId) {b : Block} (h : checkClipped p b = true) :
    StrictOnBlock p b := by
  apply OmegaClip.strictOnBlock
  simp only [checkClipped, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact empty_sound h
  · exact soundPotential p h
  · obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
    exact FrameMoment.squareTestAt_sound p ht

def acceptLeaf (p : PotentialId) (k : ℕ) (b : Block) : Bool :=
  SecondMomentReplay.acceptLeaf p k b || (k == 4 && checkClipped p b)

private theorem acceptLeaf_sound {p : PotentialId} {k : ℕ} {b : Block}
    (h : acceptLeaf p k b = true) : StrictOnBlock p b := by
  simp only [acceptLeaf, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨_, h⟩
  · exact SecondMomentReplay.acceptLeaf_sound h
  · exact checkClipped_sound p h

theorem replay_sound (p : PotentialId) (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith (acceptLeaf p) b n words = true) : StrictOnBlock p b :=
  Task_G6_4.replayPacked_sound (fun _ _ h => acceptLeaf_sound h) n [b] { rest := words }
    h b (List.mem_singleton_self b)

end FivePointEnergy.Tasks.G6.PairBatches.OmegaMomentReplay
