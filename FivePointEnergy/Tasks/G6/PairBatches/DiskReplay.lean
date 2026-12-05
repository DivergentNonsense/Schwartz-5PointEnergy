module

public import FivePointEnergy.Tasks.G6.DiskClip
public import FivePointEnergy.Tasks.G6.PairBatches.BelowReplay
public import FivePointEnergy.Tasks.G6.PairBatches.OmegaMomentReplay
import all FivePointEnergy.Tasks.G6.PairBatches.OmegaMomentReplay
import all FivePointEnergy.Tasks.G6.PairBatches.BelowReplay

/-! Opcode 11 closes the whole subtree by a point-pair comparison on the smaller disk box. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G6.PairBatches.DiskReplay

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.Batches.g4_root0_0022020

def check (p : PotentialId) (b : Block) : Bool :=
  let c := DiskClip.clip b
  OmegaMomentReplay.empty c || PairInterval.checkPotential p c

theorem sound {p : PotentialId} {b : Block} (h : check p b = true) : StrictOnBlock p b := by
  apply DiskClip.strictOnBlock
  simp only [check, Bool.or_eq_true] at h
  cases h with
  | inl h => exact OmegaMomentReplay.empty_sound h
  | inr h => exact PairInterval.soundPotential p h

def acceptLeaf (p : PotentialId) (k : ℕ) (b : Block) : Bool :=
  if k = 11 then check p b else BelowReplay.acceptLeaf p k b

theorem replay_sound (p : PotentialId) (b : Block) (n : ℕ) (words : List ℕ)
    (h : checkPackedWith (acceptLeaf p) b n words = true) : StrictOnBlock p b := by
  apply Task_G6_4.replayPacked_sound (acceptLeaf := acceptLeaf p) _ n [b] {rest := words} h b
    (List.mem_singleton_self b)
  intro k b hk
  unfold acceptLeaf at hk
  split at hk
  · exact sound hk
  · exact BelowReplay.acceptLeaf_sound k b hk

end FivePointEnergy.Tasks.G6.PairBatches.DiskReplay
